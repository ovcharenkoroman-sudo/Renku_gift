"""Бот поиска подарков для флипа (MRKT, Portals, Thermos). Только ищет и уведомляет, не покупает.

python bot.py login   - один раз: вход в Telegram (нужен для MRKT и Portals)
python bot.py mrkt    - проверка MRKT, получает один лот
python bot.py         - запуск бота
"""
import asyncio
import base64
import io
import json
import math
import os
import re
import sys
import time
from contextlib import suppress
from datetime import datetime, timezone
from html import escape
from pathlib import Path
from urllib.parse import quote, unquote

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.filters import Command, CommandObject, CommandStart, or_f
from aiogram.types import (InlineKeyboardButton, InlineKeyboardMarkup, KeyboardButton,
                           LinkPreviewOptions, Message, ReplyKeyboardMarkup, WebAppInfo)
from curl_cffi.requests import AsyncSession
from dotenv import load_dotenv
from PIL import Image
from pyrogram import Client
from pyrogram.raw import functions
from pyrogram.raw.functions.messages import RequestAppWebView
from pyrogram.raw.types import InputBotAppShortName, InputUser

BASE = Path(__file__).resolve().parent
load_dotenv(BASE / ".env")
BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
OWNER_ID = int(os.getenv("OWNER_ID") or 0)
API_ID = int(os.getenv("API_ID") or 0)
API_HASH = os.getenv("API_HASH", "").strip()
WEBAPP_URL = os.getenv("WEBAPP_URL", "").strip()
SESSION = "account"
PROXY = os.getenv("PROXY", "").strip()  # необязательно: http://user:pass@host:port
MANUAL = {m: os.getenv(f"{m.upper()}_TOKEN", "").strip() for m in ("mrkt", "portals")}
if MANUAL["portals"] and not MANUAL["portals"].startswith("tma "):
    MANUAL["portals"] = "tma " + MANUAL["portals"]
GAP = {"portal-market.com": 2.0}  # пауза между запросами к сайту, сек
LAST, COOLDOWN, AUTH_ERR = {}, {}, {}
THERMOS_VARIANT = 0
MRKT_COOKIES, MRKT_CSRF = {}, ""

MRKT_API = "https://api.tgmrkt.io/api/v1"
PORTALS_API = "https://portal-market.com/api"
THERMOS_API = "https://proxy.thermos.gifts/api/v1"
MODEL_PNG = "https://api.changes.tg/model/{}/{}.png?size=128"  # данные @GiftChanges

RULES = ["short", "distinct", "palindrome", "repeat", "triple", "ladder", "pairs", "round", "special"]
SPECIAL = {7, 13, 21, 69, 77, 100, 111, 420, 666, 777, 999, 1000, 1337, 7777, 10000}
MODES = {"cheap": "только минимальная цена", "and": "монохром И номер", "or": "монохром ИЛИ номер",
         "mono": "только монохром", "number": "только номер"}
DEFAULTS = {
    "on": True, "mrkt": True, "portals": True, "thermos": True,
    "top": 10, "gifts": "", "markup": 10.0, "min_price": 0.0, "max_price": 0.0,
    "mode": "and", "mono": 45, "black": False, "backdrops": "", "symbols": "",
    "rules": RULES, "distinct": 3, "short": 3, "numbers": "",
    "locked": False, "interval": 60, "pages": 3,
    "snipe": True, "snipe_off": 10.0, "snipe_price": 0.0,
    "black_on": True, "black_markup": 60.0, "fee": 5.0, "panic": 10.0,
}
BLACK = ("Black", "Onyx Black")
HISTORY, ALERTED = {}, {}  # флоры за час и уже отправленные тревоги


def load(name, default):
    try:
        return json.loads((BASE / name).read_text("utf-8"))
    except (OSError, ValueError):
        return default


def save(name, data):
    temp = BASE / (name + ".tmp")
    temp.write_text(json.dumps(data, ensure_ascii=False), "utf-8")
    temp.replace(BASE / name)


CFG = {**DEFAULTS, **load("settings.json", {})}
SEEN = load("seen.json", {})      # уже отправленные лоты
COLORS = load("colors.json", {})  # главные цвета моделей
BACKDROPS, FAILED, TOKENS, AUTH_TIME, STATUS = {}, {}, {}, {}, {}
WAKE = asyncio.Event()
HTTP = None


def norm(text):
    return re.sub(r"[\W_]+", "", str(text or "")).lower()


def words(text):
    return {norm(part) for part in str(text).split(",") if norm(part)}


def short(error):
    return f"{type(error).__name__}: {error}"[:160]


def apply_settings(new):
    for key, value in new.items():
        if key not in DEFAULTS:
            continue
        default = DEFAULTS[key]
        try:
            if isinstance(default, bool):
                CFG[key] = str(value).lower() in ("true", "1", "on", "да")
            elif isinstance(default, (int, float)):
                CFG[key] = type(default)(max(0.0, float(str(value).replace(",", ".") or default)))
            elif isinstance(default, list):
                items = value if isinstance(value, list) else str(value).split(",")
                CFG[key] = [str(x).strip() for x in items if str(x).strip() in RULES]
            else:
                CFG[key] = str(value).strip()[:1500]
        except (ValueError, OverflowError):
            pass
    if CFG["mode"] not in MODES:
        CFG["mode"] = "and"
    CFG["interval"] = max(30, CFG["interval"])  # чаще нельзя: аккаунт могут ограничить
    CFG["pages"] = min(max(1, CFG["pages"]), 10)
    save("settings.json", CFG)


# ---------- номер и цвет ----------

def number_tags(number):
    """Почему номер красивый. Пустой список = обычный номер."""
    s, rules, tags = str(number), set(CFG["rules"]), []
    if "short" in rules and len(s) <= CFG["short"]:
        tags.append("короткий")
    if "distinct" in rules and len(set(s)) <= CFG["distinct"]:
        tags.append(f"разных цифр: {len(set(s))}")
    if "palindrome" in rules and len(s) > 2 and s == s[::-1]:
        tags.append("зеркальный")
    if "repeat" in rules and len(s) > 3 and s in (s + s)[1:-1]:
        tags.append("повтор")
    if "triple" in rules and re.search(r"(\d)\1\1", s):
        tags.append("три подряд")
    if "ladder" in rules and any(s[i:i + 4] in "0123456789" or s[i:i + 4] in "9876543210"
                                 for i in range(len(s) - 3)):
        tags.append("лесенка")
    if "pairs" in rules and len(s) > 3 and len(s) % 2 == 0 and s[::2] == s[1::2]:
        tags.append("пары")
    if "round" in rules and len(s) > 3 and s.endswith("000"):
        tags.append("круглый")
    if "special" in rules and number in SPECIAL:
        tags.append("особый")
    if s in {x.strip() for x in CFG["numbers"].split(",")}:
        tags.append("из твоего списка")
    return tags


def lab(color):
    """RGB -> CIELAB: расстояние в нём похоже на то, как цвета различает глаз."""
    def linear(c):
        c /= 255
        return ((c + 0.055) / 1.055) ** 2.4 if c > 0.04045 else c / 12.92

    def cube(t):
        return t ** (1 / 3) if t > 0.008856 else 7.787 * t + 16 / 116

    r, g, b = (linear(c) for c in color)
    x = cube((0.4124 * r + 0.3576 * g + 0.1805 * b) / 0.95047)
    y = cube(0.2126 * r + 0.7152 * g + 0.0722 * b)
    z = cube((0.0193 * r + 0.1192 * g + 0.9505 * b) / 1.08883)
    return 116 * y - 16, 500 * (x - y), 200 * (y - z)


def palette(png):
    """Главные цвета модели [[доля, r, g, b], ...] без прозрачного фона."""
    data = Image.open(io.BytesIO(png)).convert("RGBA").tobytes()
    pixels = [tuple(data[i:i + 3]) for i in range(0, len(data), 4) if data[i + 3] > 200]
    if not pixels:
        return []
    strip = Image.new("RGB", (len(pixels), 1))
    strip.putdata(pixels)
    small = strip.quantize(12)
    table = small.getpalette()
    return [[count / len(pixels), *table[i * 3:i * 3 + 3]] for count, i in small.getcolors()]


def mono_score(colors, backdrop):
    """Сколько процентов модели того же цвета, что и фон."""
    targets = [lab(((c >> 16) & 255, (c >> 8) & 255, c & 255)) for c in backdrop]

    def same(color):
        light, a, b = lab(color)
        for t_light, t_a, t_b in targets:
            chroma = math.hypot(t_a, t_b)
            if chroma > 15 and math.hypot(a, b) < 0.4 * chroma:
                continue  # серое на цветном фоне - не монохром
            if math.hypot((light - t_light) * 0.5, a - t_a, b - t_b) < 25:
                return True
        return False

    return round(100 * sum(share for share, *color in colors if same(color)))


# ---------- сеть и вход ----------

async def http(method, url, **kwargs):
    global HTTP
    if HTTP is None:
        HTTP = AsyncSession(impersonate="chrome124", timeout=20,
                            proxies={"http": PROXY, "https": PROXY} if PROXY else None)
    host = url.split("/")[2]
    if time.time() < COOLDOWN.get(host, 0):
        raise RuntimeError(f"HTTP 429: пауза ещё {COOLDOWN[host] - time.time():.0f} с")
    for attempt in (1, 2):
        await asyncio.sleep(max(0.0, LAST.get(host, 0) + GAP.get(host, 0.5) - time.time()))
        LAST[host] = time.time()
        if host == MRKT_API.split("/")[2]:
            HTTP.cookies.clear()
        response = await HTTP.request(method, url, **kwargs)
        if host == MRKT_API.split("/")[2]:
            MRKT_COOKIES.update(dict(response.cookies))
        if response.status_code != 429:
            break
        try:
            wait = float(response.headers.get("Retry-After") or 10)
        except ValueError:
            wait = 10.0
        if attempt == 2 or wait > 30:
            COOLDOWN[host] = time.time() + max(wait, 300)
            raise RuntimeError("HTTP 429: слишком часто, отдыхаю")
        await asyncio.sleep(wait)
    if response.status_code in (401, 403):
        reason = " ".join(response.text.split())[:80] or "без объяснения"
        raise PermissionError(f"HTTP {response.status_code}: {reason}")
    if response.status_code >= 400:
        detail = " ".join(response.text.split())[:300]
        raise RuntimeError(f"HTTP {response.status_code}: {detail}")
    return response


def mrkt_headers(token):
    site = "https://cdn.tgmrkt.io"
    jar = {"access_token": token, **MRKT_COOKIES}
    return {"Authorization": token, "Origin": site, "Referer": site + "/",
            "Cookie": "; ".join(f"{k}={v}" for k, v in jar.items())}


async def mrkt_request(token, method, path, **kwargs):
    """Как сайт MRKT: для POST берём CSRF-токен из /auth/csrf и шлём в X-XSRF-TOKEN."""
    global MRKT_CSRF
    for attempt in (1, 2):
        if method == "POST" and not MRKT_CSRF:
            answer = await http("GET", f"{MRKT_API}/auth/csrf", headers=mrkt_headers(token))
            MRKT_CSRF = answer.json().get("token") or ""
            if not MRKT_CSRF:
                raise RuntimeError("MRKT не выдал CSRF-токен")
        headers = mrkt_headers(token)  # уже с cookie, которую дал /auth/csrf
        if method == "POST":
            headers["X-XSRF-TOKEN"] = MRKT_CSRF
        try:
            return await http(method, MRKT_API + path, headers=headers, **kwargs)
        except PermissionError as error:
            if "CSRF" not in str(error) or attempt == 2:
                raise
            MRKT_CSRF = ""  # устарел: берём новый


async def init_data(bot_name, app_name):
    """Ключ входа в мини-приложение маркета: то же, что происходит, когда ты открываешь маркет."""
    async with Client(SESSION, API_ID, API_HASH, workdir=str(BASE)) as app:
        peer = await app.resolve_peer(bot_name)
        bot = InputUser(user_id=peer.user_id, access_hash=peer.access_hash)
        view, main_view = None, getattr(functions.messages, "RequestMainWebView", None)
        if bot_name == "mrkt" and main_view:
            with suppress(Exception):
                view = await app.invoke(main_view(peer=peer, bot=bot, platform="android"))
        if view is None:
            view = await app.invoke(RequestAppWebView(
                peer=peer, app=InputBotAppShortName(bot_id=bot, short_name=app_name), platform="android"))
    return unquote(view.url.split("tgWebAppData=", 1)[1].split("&tgWebAppVersion", 1)[0])


async def auth(market):
    if market in TOKENS:
        return TOKENS[market]
    if MANUAL[market]:
        TOKENS[market] = MANUAL[market]
        return TOKENS[market]
    if not (BASE / f"{SESSION}.session").exists():
        raise RuntimeError("нет входа, запусти: python bot.py login")
    if time.time() - AUTH_TIME.get(market, 0) < 300:
        raise RuntimeError(f"вход не удался ({AUTH_ERR.get(market, '?')}), повторю позже")
    AUTH_TIME[market] = time.time()
    if market == "mrkt":
        global MRKT_CSRF
        MRKT_COOKIES.clear()
        MRKT_CSRF = ""
    try:
        if market == "mrkt":
            data = await init_data("mrkt", "app")
            site = "https://cdn.tgmrkt.io"
            answer = (await http("POST", f"{MRKT_API}/auth", json={"data": data, "appId": None},
                                 headers={"Origin": site, "Referer": site + "/"})).json()
            if not answer.get("token"):
                raise RuntimeError("MRKT не прислал token")
            TOKENS[market] = answer["token"]
        else:
            TOKENS[market] = "tma " + await init_data("portals", "market")
    except Exception as error:
        AUTH_ERR[market] = short(error)
        raise
    return TOKENS[market]


async def market_api(market, method, path, **kwargs):
    for attempt in (1, 2):
        token = await auth(market)
        try:
            if market == "mrkt":
                return (await mrkt_request(token, method, path, **kwargs)).json()
            site = "https://portal-market.com"
            headers = {"Authorization": token, "Origin": site, "Referer": site + "/"}
            return (await http(method, PORTALS_API + path, headers=headers, **kwargs)).json()
        except PermissionError as error:
            if attempt == 2 or "CSRF" in str(error) or time.time() - AUTH_TIME.get(market, 0) < 600:
                raise
            TOKENS.pop(market, None)  # ключ устарел: входим заново


# ---------- площадки ----------

def ton(value, nano=False):
    return float(value or 0) / (1e9 if nano else 1)


def in_future(date):
    try:
        moment = datetime.fromisoformat(str(date).replace("Z", "+00:00"))
    except ValueError:
        return False
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment > datetime.now(timezone.utc)


def lot(market, gift_id, name, model, backdrop, symbol, number, price, locked, colors=()):
    return {"market": market, "id": gift_id, "name": name, "model": model, "backdrop": backdrop,
            "symbol": symbol, "number": number, "price": price, "locked": bool(locked),
            "colors": [c for c in colors if c is not None]}


async def collections(source):
    """{ключ: {name, floor, volume, id}} для одной площадки."""
    if source == "mrkt":
        rows = await market_api("mrkt", "GET", "/gifts/collections")
        return {norm(c["name"]): {"name": c["name"], "floor": ton(c.get("floorPriceNanoTons"), True),
                                  "volume": float(c.get("volume") or 0)} for c in rows}
    if source == "portals":
        rows = (await market_api("portals", "GET", "/collections?limit=200"))["collections"]
        return {norm(c["name"]): {"name": c["name"], "id": c["id"], "floor": ton(c.get("floor_price")),
                                  "volume": float(c.get("day_volume") or 0)} for c in rows}
    rows = (await http("GET", f"{THERMOS_API}/collections")).json()
    return {norm(c["name"]): {"name": c["name"], "floor": ton(c["stats"].get("floor"), True),
                              "volume": float(c["stats"].get("count") or 0)} for c in rows}


async def mrkt_lots(info, cap, backdrops=()):
    lots, cursor = [], ""
    for _ in range(CFG["pages"]):
        body = {"collectionNames": [info["name"]], "modelNames": [], "backdropNames": list(backdrops),
                "symbolNames": [], "ordering": "Price", "lowToHigh": True,
                "maxPrice": int(cap * 1e9), "minPrice": None, "mintable": None, "number": None,
                "count": 20, "cursor": cursor, "query": None, "promotedFirst": False}
        data = await market_api("mrkt", "POST", "/gifts/saling", json=body)
        for g in data.get("gifts") or []:
            locked = (g.get("isLocked") or g.get("isLockedForSale")
                      or in_future(g.get("nextResaleDate")) or in_future(g.get("unlockDate")))
            lots.append(lot("MRKT", g.get("id"), info["name"], g.get("modelName"), g.get("backdropName"),
                            g.get("symbolName"), g.get("number"), ton(g.get("salePrice"), True), locked,
                            (g.get("backdropColorsCenterColor"), g.get("backdropColorsEdgeColor"))))
        cursor = data.get("cursor")
        if not cursor or not data.get("gifts"):
            break
    return lots


async def portals_lots(info, cap, backdrops=()):
    lots = []
    extra = "&filter_by_backdrops=" + "%2C".join(b.replace(" ", "+") for b in backdrops) if backdrops else ""
    # самые дешёвые + самые свежие объявления
    for sort, pages in (("price+asc", CFG["pages"]), ("listed_at+desc", 1)):
        offset = 0
        for _ in range(pages):
            data = await market_api("portals", "GET", (
                f"/nfts/search?offset={offset}&limit=50&sort_by={sort}&collection_ids={info['id']}"
                f"&min_price=0&max_price={math.ceil(cap)}&status=listed&exclude_bundled=true"
                "&premarket_status=all" + extra))
            rows = data.get("results") or []
            for g in rows:
                attrs = {a.get("type"): a.get("value") for a in g.get("attributes") or []}
                lots.append(lot("PORTALS", g.get("id"), info["name"], attrs.get("model"),
                                attrs.get("backdrop"), attrs.get("symbol"),
                                g.get("external_collection_number"), ton(g.get("price")),
                                in_future(g.get("unlocks_at"))))
            offset += len(rows)
            if len(rows) < 20 or ton(rows[-1].get("price")) > cap:
                break
    return lots


async def thermos_search(body):
    """Если API не принимает запрос (422), пробуем более простой и запоминаем рабочий."""
    global THERMOS_VARIANT
    variants = [body, {**body, "per_page": 20},
                {k: v for k, v in {**body, "per_page": 20}.items() if k != "price_range"}]
    for i in range(THERMOS_VARIANT, len(variants)):
        try:
            data = (await http("POST", f"{THERMOS_API}/gifts", json=variants[i])).json()
            THERMOS_VARIANT = i
            return data
        except RuntimeError as error:
            if not str(error).startswith("HTTP 422") or i == len(variants) - 1:
                raise


async def thermos_lots(info, cap, backdrops=()):
    lots = []
    for page in range(1, CFG["pages"] + 1):
        body = {"collections": [info["name"]], "ordering": "PRICE_ASC", "page": page,
                "per_page": 50, "price_range": {"max": str(int(cap * 1e9))}}
        if backdrops:
            body["backdrops"] = list(backdrops)
        data = await thermos_search(body)
        for g in data.get("items") or []:
            market = str(g.get("marketplace") or "").upper()
            if market == "TONNEL":  # маркет закрыт
                continue
            lots.append(lot(market, g.get("external_id"), info["name"], (g.get("model") or {}).get("name"),
                            (g.get("backdrop") or {}).get("name"), (g.get("symbol") or {}).get("name"),
                            g.get("number"), ton(g.get("price"), True), in_future(g.get("unlock_date"))))
        if not data.get("items") or page >= int(data.get("pages") or 1):
            break
    return lots


LOTS = {"mrkt": mrkt_lots, "portals": portals_lots, "thermos": thermos_lots}


# ---------- фильтры ----------

async def mono_of(item):
    backdrop = BACKDROPS.get(norm(item["backdrop"]))
    if not backdrop or not item["model"]:
        return None
    key = f"{item['name']}|{item['model']}"
    if key not in COLORS:
        if time.time() - FAILED.get(key, 0) < 3600:
            return None
        try:
            url = MODEL_PNG.format(quote(item["name"], safe=""), quote(item["model"], safe=""))
            COLORS[key] = palette((await http("GET", url)).content)
            save("colors.json", COLORS)
        except Exception as error:
            FAILED[key] = time.time()
            STATUS["картинки моделей"] = f"❌ {key}: {short(error)}"
            return None
    return mono_score(COLORS[key], backdrop)


async def evaluate(item, floor, ref=None):
    """Возвращает описание находки или None, если лот не проходит фильтры."""
    price, mode = item["price"], CFG["mode"]
    if item["number"] is None or price <= 0 or (item["locked"] and not CFG["locked"]):
        return None
    if price < CFG["min_price"]:
        return None
    if CFG["max_price"] and price > CFG["max_price"]:
        return None
    tags = number_tags(int(item["number"]))
    black = norm(item["backdrop"]) in ("black", "onyxblack")
    match = {"tags": tags, "score": None, "mono": False, "black": black, "floor": floor, "ref": ref,
             "kind": "", "profit": (ref * (1 - CFG["fee"] / 100) / price - 1) * 100 if ref else None}
    # чёрные фоны оцениваются отдельно: свой допуск над флором
    if black and CFG["black_on"] and price <= floor * (1 + CFG["black_markup"] / 100) + 1e-9:
        return {**match, "kind": "⚫ Выгодный чёрный фон"}
    if words(CFG["backdrops"]) and norm(item["backdrop"]) not in words(CFG["backdrops"]):
        return None
    if (CFG["snipe"] or mode == "cheap") and (
            price <= CFG["snipe_price"] or (ref and price <= ref * (1 - CFG["snipe_off"] / 100))):
        return {**match, "kind": "📉 Дно рынка"}
    if mode == "cheap" or price > floor * (1 + CFG["markup"] / 100) + 1e-9:
        return None
    if mode in ("and", "number") and not tags:
        return None
    score = await mono_of(item) if mode != "number" else None
    mono = (score is not None and score >= CFG["mono"]) or (CFG["black"] and black)
    if (mode in ("and", "mono") and not mono) or (mode == "or" and not (mono or tags)):
        return None
    return {**match, "score": score, "mono": mono}


def card(item, match):
    over = (item["price"] / match["floor"] - 1) * 100
    liked = " 🎭" if norm(item["symbol"]) in words(CFG["symbols"]) else ""
    lines = [
        f"{'🔥' if match['mono'] and match['tags'] else '🎁'} <b>{escape(item['name'])} #{item['number']}</b>",
        f"💰 {item['price']:.2f} TON (флор {match['floor']:.2f}, {over:+.0f}%)",
        f"🛒 {escape(item['market'])}",
        f"Модель: {escape(str(item['model']))}",
        f"Фон: {escape(str(item['backdrop']))}" + (" ⚫" if match["black"] else ""),
        f"Узор: {escape(str(item['symbol']))}{liked}",
    ]
    if match["kind"]:
        lines.insert(0, match["kind"])
    if match["ref"]:
        gain = match["ref"] * (1 - CFG["fee"] / 100) - item["price"]
        lines.append(f"📈 Следующий{' чёрный' if match['black'] else ''} лот {match['ref']:.2f}: "
                     f"прибыль ≈ {gain:+.2f} TON ({match['profit']:+.0f}%)")
    if match["score"] is not None:
        lines.append(f"{'✅' if match['mono'] else '➖'} Монохром: {match['score']}%")
    if match["tags"]:
        lines.append("✅ Номер: " + ", ".join(match["tags"]))
    return "\n".join(lines)


async def notify(bot, item, match):
    gift_url = f"https://t.me/nft/{re.sub(r'[^A-Za-z0-9]', '', item['name'])}-{item['number']}"
    row = [InlineKeyboardButton(text="👀 Подарок", url=gift_url)]
    if item["market"] == "MRKT":
        link = f"https://t.me/mrkt/app?startapp={str(item['id']).replace('-', '')}"
        row.append(InlineKeyboardButton(text="🛒 MRKT", url=link))
    elif item["market"].startswith("PORTAL"):
        link = f"https://t.me/portals/market?startapp=gift_{item['id']}"
        row.append(InlineKeyboardButton(text="🛒 Portals", url=link))
    await bot.send_message(
        OWNER_ID, card(item, match), reply_markup=InlineKeyboardMarkup(inline_keyboard=[row]),
        link_preview_options=LinkPreviewOptions(url=gift_url, prefer_large_media=True))


async def still_listed(item, limit):
    """У Thermos данные из кэша: перед уведомлением проверяем, что лот ещё продаётся."""
    if item["via"] != "thermos":
        return True
    try:
        url = f"{THERMOS_API}/gifts/{item['market']}/{item['id']}"
        item["price"] = ton((await http("GET", url)).json()["gift"]["price"], True)
        return item["price"] <= limit
    except Exception as error:
        return "404" not in str(error)


# ---------- поиск ----------

def pick_collections(found):
    if not found:  # ни одна площадка не ответила
        return []
    wanted = words(CFG["gifts"])
    if wanted:
        known = {key for data in found.values() for key in data}
        missing = wanted - known
        STATUS.pop("не нашёл подарки", None)
        if missing:
            STATUS["не нашёл подарки"] = ", ".join(sorted(missing))
        return sorted(wanted & known)
    STATUS.pop("не нашёл подарки", None)
    for source in ("mrkt", "portals", "thermos"):  # топ по обороту: сначала MRKT
        if source in found:
            ranked = sorted(found[source], key=lambda k: found[source][k]["volume"], reverse=True)
            STATUS.pop("топ", None)
            if source == "thermos" and CFG["top"]:
                STATUS["топ"] = "без входа считаю по числу лотов, лучше впиши подарки вручную"
            return ranked[:CFG["top"]] if CFG["top"] else ranked
    return []


async def scan(bot):
    started, known, errors, found = time.time(), {}, {}, {}
    for source in LOTS:
        STATUS.pop(source, None)
        if not CFG[source]:
            continue
        if source != "thermos" and not (MANUAL[source] or (API_ID and API_HASH)):
            STATUS[source] = "выключена: нет API_ID и API_HASH"
            continue
        try:
            known[source] = await collections(source)
            STATUS[source] = "✅"
        except Exception as error:
            STATUS[source] = "❌ " + short(error)
            print(source, short(error), flush=True)
    if len(BACKDROPS) < 60 and CFG["mode"] != "number":  # всего фонов около 80
        try:
            for b in (await http("GET", f"{THERMOS_API}/backdrops")).json():
                BACKDROPS[norm(b["name"])] = [b["center_color"], b["edge_color"]]
            STATUS.pop("фоны", None)
        except Exception as error:
            STATUS["фоны"] = "❌ " + short(error)

    keys = pick_collections(known)
    for key in keys:
        floors = [known[s][key]["floor"] for s in ("mrkt", "portals") if key in known.get(s, {})]
        floors = [f for f in floors if f > 0] or [known.get("thermos", {}).get(key, {}).get("floor", 0)]
        floor = min(floors)
        if floor <= 0:
            continue
        # паник-сейл: флор упал относительно максимума за час
        tag = (key, tuple(s for s in ("mrkt", "portals") if key in known.get(s, {})))
        history = [(t, f) for t, f in HISTORY.get(tag, []) if started - t < 3600]
        high = max((f for _, f in history), default=0)
        if (CFG["panic"] and high and floor <= high * (1 - CFG["panic"] / 100)
                and started - ALERTED.get(tag, 0) > 3600):
            ALERTED[tag] = started
            title = next(d[key]["name"] for d in known.values() if key in d)
            with suppress(Exception):
                await bot.send_message(OWNER_ID, f"🚨 <b>{escape(title)}</b>: флор упал "
                                       f"{high:.2f} → {floor:.2f} TON ({(floor / high - 1) * 100:.0f}%)")
        HISTORY[tag] = history + [(started, floor)]
        wide = 30 if CFG["snipe"] or CFG["mode"] == "cheap" else 0  # чтобы видеть следующий лот
        queries = [(floor * (1 + max(CFG["markup"], wide) / 100), ())]
        if CFG["black_on"]:
            queries.append((floor * (1 + CFG["black_markup"] / 100) * 1.5, BLACK))  # с запасом: нужен следующий лот
        if CFG["max_price"]:
            queries = [(min(c, CFG["max_price"]), b) for c, b in queries]
        for source, data in known.items():
            if key not in data or errors.get(source, 0) >= 3:  # сломанную площадку не долбим
                continue
            try:
                items = []
                for cap, backdrops in queries:
                    items += await LOTS[source](data[key], cap, backdrops)
                for item in items:
                    item["via"] = source
                    if item["colors"]:
                        BACKDROPS[norm(item["backdrop"])] = item["colors"]
                    same = (key, item["number"])  # один подарок на разных площадках
                    if same not in found or item["price"] < found[same][0]["price"]:
                        found[same] = (item, floor)
            except Exception as error:
                errors[source] = errors.get(source, 0) + 1
                STATUS[source] = f"❌ {key}: {short(error)}"
                if "CSRF" in str(error):
                    errors[source] = 3
                    STATUS[source] = "❌ CSRF: останови бота, запусти python bot.py mrkt и пришли, что он напишет"
                if "CAPTCHA" in str(error):
                    errors[source] = 3
                    STATUS[source] = "❌ MRKT просит капчу: открой @mrkt, пройди её и нажми «⏯» дважды"
                print(source, key, short(error), flush=True)
            await asyncio.sleep(0.4)

    matches, ladder = [], {}
    for (key, _), (item, _) in found.items():  # цены по коллекциям: чёрные отдельно
        if CFG["locked"] or not item["locked"]:
            group = (key, norm(item["backdrop"]) in ("black", "onyxblack"))
            ladder.setdefault(group, []).append((item["price"], str(item["number"])))
    for (key, number), (item, floor) in found.items():
        seen_key = f"{key}:{number}:{item['price']:.3f}"
        if seen_key not in SEEN and (match := await evaluate(item, floor, min(
                (p for p, n in ladder.get((key, norm(item["backdrop"]) in ("black", "onyxblack")), [])
                 if n != str(number)), default=None))):
            matches.append((item, match, seen_key))
    # сначала «и монохром, и номер», потом самые близкие к флору
    matches.sort(key=lambda m: (not m[1]["kind"], -(m[1]["profit"] if m[1]["profit"] is not None else -999)))
    for item, match, seen_key in matches[:10]:  # остальные придут в следующий круг
        if await still_listed(item, item["price"] + 1e-9):
            await notify(bot, item, match)
            await asyncio.sleep(1.1)
        SEEN[seen_key] = time.time()
        save("seen.json", SEEN)
    for old in [k for k, t in SEEN.items() if time.time() - t > 14 * 86400]:
        del SEEN[old]
    STATUS["последний круг"] = (f"{datetime.now():%H:%M:%S}, коллекций {len(keys)}, лотов {len(found)}, "
                                f"новых находок {len(matches)}, {time.time() - started:.0f} с")


async def scan_loop(bot):
    while True:
        WAKE.clear()
        if CFG["on"] and OWNER_ID:
            try:
                await scan(bot)
                STATUS.pop("ошибка", None)
            except Exception as error:
                STATUS["ошибка"] = short(error)
                print("Ошибка поиска:", short(error), flush=True)
        with suppress(asyncio.TimeoutError):
            await asyncio.wait_for(WAKE.wait(), CFG["interval"])


# ---------- команды бота ----------

router = Router()
router.message.filter(F.from_user.id == OWNER_ID)


def keyboard():
    web_app = None
    if WEBAPP_URL:
        packed = base64.urlsafe_b64encode(json.dumps(CFG, ensure_ascii=False).encode()).decode()
        web_app = WebAppInfo(url=f"{WEBAPP_URL}{'&' if '?' in WEBAPP_URL else '?'}s={packed}")
    return ReplyKeyboardMarkup(resize_keyboard=True, keyboard=[
        [KeyboardButton(text="⚙️ Фильтры", web_app=web_app)],
        [KeyboardButton(text="📊 Статус"), KeyboardButton(text="⏯ Пауза/старт")]])


def summary():
    gifts = escape(CFG["gifts"]) or (f"топ-{CFG['top']}" if CFG["top"] else "все")
    return (f"{'▶️ Ищу' if CFG['on'] else '⏸ Пауза'}: не дороже флора +{CFG['markup']:g}%\n"
            f"Режим: {MODES[CFG['mode']]}, монохром от {CFG['mono']}%\n"
            f"Дно: {'вкл' if CFG['snipe'] else 'выкл'} (−{CFG['snipe_off']:g}%), "
            f"чёрные: {'+' + format(CFG['black_markup'], 'g') + '%' if CFG['black_on'] else 'выкл'}\n"
            f"Коллекции: {gifts}, проверка раз в {CFG['interval']} с")


@router.message(F.web_app_data)
async def from_panel(message: Message):
    try:
        apply_settings(json.loads(message.web_app_data.data))
    except (ValueError, AttributeError):
        await message.answer("Не смог прочитать настройки, попробуй ещё раз.")
        return
    WAKE.set()
    await message.answer("✅ Сохранено\n" + summary(), reply_markup=keyboard())


@router.message(CommandStart())
async def start(message: Message):
    hint = "" if WEBAPP_URL else "\n\nПанель не подключена (нет WEBAPP_URL). Пока меняй так: /set markup 15"
    await message.answer("Ищу подарки для флипа. Картинки моделей: @GiftChanges\n\n" + summary() + hint,
                         reply_markup=keyboard())


@router.message(Command("set"))
async def set_value(message: Message, command: CommandObject):
    key, _, value = (command.args or "").partition(" ")
    if key not in DEFAULTS:
        await message.answer("Пример: /set markup 15\nКлючи: " + ", ".join(DEFAULTS))
        return
    apply_settings({key: value})
    WAKE.set()
    await message.answer(f"✅ {key} = {escape(str(CFG[key]))}", reply_markup=keyboard())


@router.message(or_f(Command("status"), F.text == "📊 Статус"))
async def show_status(message: Message):
    lines = "\n".join(f"{k}: {escape(str(v))}" for k, v in STATUS.items())
    await message.answer(summary() + "\n\n" + (lines or "Первый круг ещё не закончился."))


@router.message(F.text == "⏯ Пауза/старт")
async def pause(message: Message):
    apply_settings({"on": not CFG["on"]})
    WAKE.set()
    await message.answer(summary(), reply_markup=keyboard())


@router.message(F.text == "⚙️ Фильтры")
async def no_panel(message: Message):
    text = ("Обновил кнопку, нажми «⚙️ Фильтры» ещё раз." if WEBAPP_URL else
            "Панель не подключена: добавь WEBAPP_URL в .env и перезапусти бота.")
    await message.answer(text, reply_markup=keyboard())


async def mrkt_check():
    body = {"count": 1, "cursor": "", "collectionNames": [], "modelNames": [],
            "backdropNames": [], "symbolNames": [], "ordering": "Price", "lowToHigh": True}
    try:
        data = await market_api("mrkt", "POST", "/gifts/saling", json=body)
        print("MRKT ✅ лоты получены:", len(data.get("gifts") or []))
    except Exception as error:
        print("MRKT ❌", short(error))


async def main():
    if sys.argv[1:] == ["mrkt"]:
        await mrkt_check()
        return
    if sys.argv[1:] == ["login"]:
        for title, args in (("MRKT", ("mrkt", "app")), ("Portals", ("portals", "market"))):
            await init_data(*args)
            print(title, "✅ вход есть")
        return
    if not BOT_TOKEN:
        sys.exit("Впиши BOT_TOKEN в файл .env")
    bot = Bot(BOT_TOKEN, default=DefaultBotProperties(parse_mode="HTML"))
    dispatcher = Dispatcher()
    if OWNER_ID:
        dispatcher.include_router(router)
    else:
        @dispatcher.message()
        async def show_id(message: Message):
            await message.answer(f"Твой ID: <code>{message.from_user.id}</code>\n"
                                 "Впиши его в OWNER_ID в файле .env и перезапусти бота.")
    print("Панель:", "подключена" if WEBAPP_URL else "нет WEBAPP_URL в .env", flush=True)
    if OWNER_ID:
        with suppress(Exception):
            await bot.send_message(OWNER_ID, "Бот запущен.\n" + summary(), reply_markup=keyboard())
    scanner = asyncio.create_task(scan_loop(bot))
    try:
        await dispatcher.start_polling(bot)
    finally:
        scanner.cancel()


if __name__ == "__main__":
    asyncio.run(main())
