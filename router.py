#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
تطبيق الراوتر - نسخة واحدة، بايثون قياسي فقط.
Router control app for Zyxel VMG3625-T50B (WE Egypt) running in Termux.
Part 1: pure-python AES-256-CBC and RSA (PKCS#1 v1.5) needed by the router API.
"""

import base64
import binascii
import json
import os
import random
import re
import socket
import ssl
import sys
import tempfile
import threading
import time
import traceback
import urllib.parse
from datetime import datetime

APP_VERSION = "1.0.1"


# ----------------------------------------------------------------------------
# GF(2^8) helpers and AES tables (computed once, no external packages)
# ----------------------------------------------------------------------------

def _gf_mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r


def _gf_pow(a, n):
    r = 1
    while n:
        if n & 1:
            r = _gf_mul(r, a)
        a = _gf_mul(a, a)
        n >>= 1
    return r


def _rotl8(x, n):
    return ((x << n) | (x >> (8 - n))) & 0xFF


def _build_sbox():
    sbox = [0] * 256
    for x in range(256):
        b = 0 if x == 0 else _gf_pow(x, 254)
        s = b ^ _rotl8(b, 1) ^ _rotl8(b, 2) ^ _rotl8(b, 3) ^ _rotl8(b, 4) ^ 0x63
        sbox[x] = s
    inv = [0] * 256
    for i, v in enumerate(sbox):
        inv[v] = i
    return sbox, inv


SBOX, INV_SBOX = _build_sbox()
MUL2 = [_gf_mul(i, 2) for i in range(256)]
MUL3 = [_gf_mul(i, 3) for i in range(256)]
MUL9 = [_gf_mul(i, 9) for i in range(256)]
MUL11 = [_gf_mul(i, 11) for i in range(256)]
MUL13 = [_gf_mul(i, 13) for i in range(256)]
MUL14 = [_gf_mul(i, 14) for i in range(256)]


class AES(object):
    """Minimal AES (128/192/256) block cipher, CBC helpers included."""

    def __init__(self, key):
        if len(key) not in (16, 24, 32):
            raise ValueError("AES key must be 16, 24 or 32 bytes")
        self.key = bytes(key)
        self.nk = len(key) // 4
        self.nr = self.nk + 6
        self._expand()

    def _expand(self):
        nk, nr = self.nk, self.nr
        w = [list(self.key[4 * i:4 * i + 4]) for i in range(nk)]
        rcon = 1
        for i in range(nk, 4 * (nr + 1)):
            temp = list(w[i - 1])
            if i % nk == 0:
                temp = temp[1:] + temp[:1]
                temp = [SBOX[b] for b in temp]
                temp[0] ^= rcon
                rcon = _gf_mul(rcon, 2)
            elif nk > 6 and i % nk == 4:
                temp = [SBOX[b] for b in temp]
            w.append([w[i - nk][j] ^ temp[j] for j in range(4)])
        self.w = w

    def _add_round_key(self, s, rnd):
        w = self.w
        for c in range(4):
            k = w[rnd * 4 + c]
            for r in range(4):
                s[4 * c + r] ^= k[r]

    @staticmethod
    def _shift_rows(s):
        out = [0] * 16
        for r in range(4):
            for c in range(4):
                out[4 * c + r] = s[4 * ((c + r) % 4) + r]
        return out

    @staticmethod
    def _inv_shift_rows(s):
        out = [0] * 16
        for r in range(4):
            for c in range(4):
                out[4 * ((c + r) % 4) + r] = s[4 * c + r]
        return out

    @staticmethod
    def _mix_columns(s):
        out = [0] * 16
        for c in range(4):
            a0, a1, a2, a3 = s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]
            out[4 * c] = MUL2[a0] ^ MUL3[a1] ^ a2 ^ a3
            out[4 * c + 1] = a0 ^ MUL2[a1] ^ MUL3[a2] ^ a3
            out[4 * c + 2] = a0 ^ a1 ^ MUL2[a2] ^ MUL3[a3]
            out[4 * c + 3] = MUL3[a0] ^ a1 ^ a2 ^ MUL2[a3]
        return out

    @staticmethod
    def _inv_mix_columns(s):
        out = [0] * 16
        for c in range(4):
            a0, a1, a2, a3 = s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]
            out[4 * c] = MUL14[a0] ^ MUL11[a1] ^ MUL13[a2] ^ MUL9[a3]
            out[4 * c + 1] = MUL9[a0] ^ MUL14[a1] ^ MUL11[a2] ^ MUL13[a3]
            out[4 * c + 2] = MUL13[a0] ^ MUL9[a1] ^ MUL14[a2] ^ MUL11[a3]
            out[4 * c + 3] = MUL11[a0] ^ MUL13[a1] ^ MUL9[a2] ^ MUL14[a3]
        return out

    def encrypt_block(self, block):
        s = list(block)
        self._add_round_key(s, 0)
        for rnd in range(1, self.nr):
            s = [SBOX[b] for b in s]
            s = self._shift_rows(s)
            s = self._mix_columns(s)
            self._add_round_key(s, rnd)
        s = [SBOX[b] for b in s]
        s = self._shift_rows(s)
        self._add_round_key(s, self.nr)
        return bytes(s)

    def decrypt_block(self, block):
        s = list(block)
        self._add_round_key(s, self.nr)
        for rnd in range(self.nr - 1, 0, -1):
            s = self._inv_shift_rows(s)
            s = [INV_SBOX[b] for b in s]
            self._add_round_key(s, rnd)
            s = self._inv_mix_columns(s)
        s = self._inv_shift_rows(s)
        s = [INV_SBOX[b] for b in s]
        self._add_round_key(s, 0)
        return bytes(s)


def pkcs7_pad(data, block=16):
    n = block - (len(data) % block)
    return data + bytes([n]) * n


def pkcs7_unpad(data, block=16):
    if not data or len(data) % block:
        return data
    n = data[-1]
    if n == 0 or n > block or data[-n:] != bytes([n]) * n:
        return data
    return data[:-n]


def aes_cbc_encrypt(key, iv, plaintext):
    aes = AES(key)
    iv = (iv + b"\x00" * 16)[:16]
    data = pkcs7_pad(plaintext)
    out = bytearray()
    prev = iv
    for i in range(0, len(data), 16):
        block = bytes(a ^ b for a, b in zip(data[i:i + 16], prev))
        enc = aes.encrypt_block(block)
        out += enc
        prev = enc
    return bytes(out)


def aes_cbc_decrypt(key, iv, ciphertext):
    aes = AES(key)
    iv = (iv + b"\x00" * 16)[:16]
    if len(ciphertext) % 16:
        raise ValueError("ciphertext is not a multiple of 16 bytes")
    out = bytearray()
    prev = iv
    for i in range(0, len(ciphertext), 16):
        block = ciphertext[i:i + 16]
        dec = aes.decrypt_block(block)
        out += bytes(a ^ b for a, b in zip(dec, prev))
        prev = block
    return pkcs7_unpad(bytes(out))


# ----------------------------------------------------------------------------
# RSA (encrypt only) + PEM/DER parsing
# ----------------------------------------------------------------------------

def _der_read(data, i):
    tag = data[i]
    i += 1
    length = data[i]
    i += 1
    if length & 0x80:
        n = length & 0x7F
        if n == 0 or n > 4:
            raise ValueError("unsupported DER length")
        length = int.from_bytes(data[i:i + n], "big")
        i += n
    return tag, data[i:i + length], i + length


def parse_rsa_public_key(pem_text):
    """Return (n, e) from a PEM public key (SPKI or PKCS#1)."""
    if not pem_text:
        raise ValueError("empty key")
    text = pem_text.strip()
    if "-----BEGIN" not in text:
        # Some firmwares return the base64 body without the header lines.
        body = re.sub(r"[^A-Za-z0-9+/=]", "", text)
        if len(body) < 64:
            raise ValueError("no PEM key in reply")
        der = base64.b64decode(body + "=" * (-len(body) % 4))
    else:
        body = re.sub(r"-----[^-]+-----", "", text)
        body = re.sub(r"\s+", "", body)
        der = base64.b64decode(body)

    tag, seq, _ = _der_read(der, 0)
    if tag != 0x30:
        raise ValueError("not a DER sequence")
    tag, first, nxt = _der_read(seq, 0)
    if tag == 0x30:  # SPKI: algorithm + bit string
        tag2, bitstr, _ = _der_read(seq, nxt)
        if tag2 != 0x03:
            raise ValueError("no bit string in SPKI")
        inner = bitstr[1:]
        tag3, seq2, _ = _der_read(inner, 0)
        if tag3 != 0x30:
            raise ValueError("bad inner sequence")
        tag4, nb, nxt2 = _der_read(seq2, 0)
        tag5, eb, _ = _der_read(seq2, nxt2)
        return int.from_bytes(nb, "big"), int.from_bytes(eb, "big")
    if tag == 0x02:  # PKCS#1: modulus, exponent
        tag2, eb, _ = _der_read(seq, nxt)
        return int.from_bytes(first, "big"), int.from_bytes(eb, "big")
    raise ValueError("unsupported RSA key layout")


def rsa_encrypt_pkcs1(pem_text, message, rng=None):
    n, e = parse_rsa_public_key(pem_text)
    k = (n.bit_length() + 7) // 8
    msg = message if isinstance(message, bytes) else message.encode()
    if len(msg) > k - 11:
        raise ValueError("message too long for RSA key")
    rng = rng or random.SystemRandom()
    ps_len = k - len(msg) - 3
    ps = bytes(rng.choice(range(1, 256)) for _ in range(ps_len))
    em = b"\x00\x02" + ps + b"\x00" + msg
    m = int.from_bytes(em, "big")
    c = pow(m, e, n)
    return c.to_bytes(k, "big")


def rsa_decrypt_pkcs1(n, d, ciphertext):
    k = (n.bit_length() + 7) // 8
    c = int.from_bytes(ciphertext, "big")
    em = pow(c, d, n).to_bytes(k, "big")
    if em[0] != 0 or em[1] != 2:
        raise ValueError("bad PKCS#1 block")
    idx = em.find(b"\x00", 2)
    if idx < 0:
        raise ValueError("bad PKCS#1 padding")
    return em[idx + 1:]

# ----------------------------------------------------------------------------
# Router client: login handshake, encrypted calls, diagnostics log
# ----------------------------------------------------------------------------

class RouterError(Exception):
    """Error with an Arabic message for the screen and a technical detail for diag."""

    def __init__(self, ar, detail="", kind="error"):
        Exception.__init__(self, ar)
        self.ar = ar
        self.detail = detail
        self.kind = kind


class DiagLog(object):
    """Ring buffer of every router call, so a screenshot can debug the WE firmware."""

    def __init__(self, limit=120):
        self.limit = limit
        self.items = []
        self.lock = threading.Lock()

    def add(self, method, url, status, request_body, response_body, note="", ok=True):
        item = {
            "time": datetime.now().strftime("%H:%M:%S"),
            "method": method,
            "url": url,
            "status": status,
            "note": note,
            "ok": ok,
            "request": redact(request_body),
            "response": redact(response_body),
        }
        with self.lock:
            self.items.append(item)
            if len(self.items) > self.limit:
                self.items = self.items[-self.limit:]

    def snapshot(self):
        with self.lock:
            return list(reversed(self.items))

    def clear(self):
        with self.lock:
            self.items = []


def redact(text):
    if text is None:
        return ""
    if not isinstance(text, str):
        try:
            text = json.dumps(text, ensure_ascii=False)
        except Exception:
            text = str(text)
    text = re.sub(r'("sessionkey"\s*:\s*")[^"]*(")', r'\1***\2', text)
    text = re.sub(r'("Input_Passwd"\s*:\s*")[^"]*(")', r'\1***\2', text)
    text = re.sub(r'(Session=)[^;\s]+', r'\1***', text)
    if len(text) > 6000:
        text = text[:6000] + "\n... (تم قطع النص الطويل)"
    return text


def mac_norm(mac):
    if not mac:
        return ""
    m = re.sub(r"[^0-9A-Fa-f]", "", mac).upper()
    if len(m) != 12:
        return (mac or "").strip()
    return ":".join(m[i:i + 2] for i in range(0, 12, 2))


class RouterClient(object):
    """Talks to the Zyxel/WE router. One session per process, guarded by a lock."""

    def __init__(self, host="192.168.1.1", password="", user="admin",
                 scheme="https", port=None, diag=None, timeout=5):
        self.host = host
        self.user = user
        self.password = password
        self.scheme = scheme
        self.port = port
        self.diag = diag or DiagLog()
        self.timeout = timeout
        self.lock = threading.RLock()
        self.aes_key = None
        self.iv_full = None
        self.csrf = None
        self.cookie = None
        self.logged_in = False
        self.last_used = 0.0
        self.router_info = {}
        self.notes = []
        self.last_login_seconds = None
        self.login_attempts = 1
        self._ssl_ctx = ssl._create_unverified_context()

    # -- low level ---------------------------------------------------------
    def _conn(self, timeout=None):
        timeout = timeout or self.timeout
        if self.scheme == "https":
            return _http_client.HTTPSConnection(self.host, self.port or 443,
                                                timeout=timeout, context=self._ssl_ctx)
        return _http_client.HTTPConnection(self.host, self.port or 80, timeout=timeout)

    def _request(self, method, path, body=None, extra_headers=None, note="", timeout=None):
        headers = {
            "Host": self.host,
            "User-Agent": "Mozilla/5.0 (Linux; Android 14) router-app/" + APP_VERSION,
            "Accept": "application/json, text/plain, */*",
            "Content-Type": "application/json",
            "Connection": "close",
        }
        if self.cookie:
            headers["Cookie"] = "Session=" + self.cookie
        if self.csrf:
            headers["CSRFToken"] = self.csrf
        if extra_headers:
            headers.update(extra_headers)
        data = None
        if body is not None:
            data = body if isinstance(body, bytes) else body.encode("utf-8")
        conn = self._conn(timeout)
        try:
            conn.request(method, path, body=data, headers=headers)
            resp = conn.getresponse()
            raw = resp.read()
            status = resp.status
            hdrs = resp.getheaders()
        except socket.timeout as exc:
            self.diag.add(method, path, 0, body, "", "timeout after %ss: %s" % (timeout or self.timeout, exc), False)
            raise RouterError(
                "الراوتر بطيء ومردّش في الوقت المحدد (%s ثانية). جرّب تاني، ولو دايمًا بيحصل زوّد وقت الانتظار من الإعدادات." % (timeout or self.timeout),
                "Timeout after %ss on %s %s" % (timeout or self.timeout, method, path), "timeout")
        except ssl.SSLError as exc:
            self.diag.add(method, path, 0, body, "", "SSL error: %s" % exc, False)
            raise RouterError(
                "مش قادر أفتح اتصال آمن بالراوتر. اتأكد إنك على واي فاي البيت.",
                "SSLError: %s" % exc)
        except OSError as exc:
            self.diag.add(method, path, 0, body, "", "network error: %s" % exc, False)
            raise RouterError(
                "الراوتر مش بيرد. اتأكد إن الموبايل متوصل بواي فاي البيت وإن الراوتر شغال.",
                "Network: %s" % exc, "network")
        finally:
            try:
                conn.close()
            except Exception:
                pass
        text = raw.decode("utf-8", "replace")
        for name, value in hdrs:
            if name.lower() == "set-cookie" and value.startswith("Session="):
                self.cookie = value.split(";")[0].split("=", 1)[1]
        self.diag.add(method, path, status, body, text, note, 200 <= status < 300)
        return status, text

    # -- login -------------------------------------------------------------
    def get_plain_json(self, path, timeout=None):
        status, text = self._request("GET", path, note="بدون تسجيل دخول", timeout=timeout)
        try:
            return json.loads(text)
        except Exception:
            raise RouterError(
                "الراوتر رد بحاجة مش متوقعة، وغالباً الفيرموير بتاع WE مقفّل الواجهة اللي التطبيق بيستخدمها. صوّر شاشة التشخيص وابعت الصورة.",
                "non-JSON reply (%s): %s" % (status, text[:400]))

    def fetch_info(self, timeout=None):
        info = {}
        try:
            basic = self.get_plain_json("/getBasicInformation", timeout=timeout)
            info["model"] = basic.get("ModelName") or basic.get("Model") or ""
            info["firmware"] = basic.get("SoftwareVersion") or basic.get("FirmwareVersion") or ""
            info["basic_raw"] = basic
        except RouterError:
            raise
        self.router_info = info
        return info

    def _fetch_pubkey(self, timeout=None):
        last_err = None
        for path in ("/getRSAPublicKey", "/getRSAPublickKey", "/getRSAPublickey"):
            try:
                data = self.get_plain_json(path, timeout=timeout)
            except RouterError as exc:
                last_err = exc
                continue
            key = None
            if isinstance(data, dict):
                for k in ("RSAPublicKey", "PublicKey", "publicKey", "RSAPublickey"):
                    if data.get(k):
                        key = data[k]
                        break
            if key and str(key).strip().lower() not in ("none", "null", "0", ""):
                return str(key)
            if key is not None:
                return None  # router says: no RSA, plain login
        raise RouterError(
            "الراوتر مش راضي يديني مفتاح التشفير. جرب تقفل الصفحة وتفتح التطبيق تاني.",
            "pubkey fetch failed: %s" % (last_err.detail if last_err else "no reply"))

    def login(self, force=False, probe=None):
        """Log in. With probe=N: check the router answers within N seconds first, then log
        in with the full configured timeout, so a slow but alive router still connects."""
        if probe:
            started = time.time()
            self.login_attempts = 1
            try:
                self.get_plain_json("/getBasicInformation", timeout=probe)
            except RouterError as exc:
                if exc.kind in ("timeout", "network"):
                    self.notes.append("المحاولة السريعة (%ss) مردّتش، بنعيد بمهلة %ss" % (probe, self.timeout))
                    self.login_attempts = 2
                else:
                    raise
            try:
                return self._login_once(force=True, timeout=self.timeout)
            finally:
                self.last_login_seconds = round(time.time() - started, 1)
        return self._login_once(force, self.timeout)

    def _login_once(self, force=False, timeout=None):
        with self.lock:
            if self.logged_in and not force and (time.time() - self.last_used) < 200:
                return True
            self.logged_in = False
            self.csrf = None
            self.aes_key = None
            info = self.fetch_info(timeout=timeout)
            pem = self._fetch_pubkey(timeout=timeout)
            payload = {
                "Input_Account": self.user,
                "Input_Passwd": base64.b64encode(self.password.encode("utf-8")).decode(),
                "currLang": "en",
                "RememberPassword": 0,
                "SHA512_password": False,
            }
            body_text = json.dumps(payload)
            if pem:
                self.aes_key = os.urandom(32)
                self.iv_full = os.urandom(32)
                enc = aes_cbc_encrypt(self.aes_key, self.iv_full, body_text.encode("utf-8"))
                wrapped = rsa_encrypt_pkcs1(pem, base64.b64encode(self.aes_key))
                envelope = {
                    "content": base64.b64encode(enc).decode(),
                    "key": base64.b64encode(wrapped).decode(),
                    "iv": base64.b64encode(self.iv_full).decode(),
                }
                send_body = json.dumps(envelope)
            else:
                send_body = body_text
            started = time.time()
            status, text = self._request("POST", "/UserLogin", send_body, note="تسجيل الدخول", timeout=timeout)
            data = self._decode_response(text, status, "login")
            result = str(data.get("result", ""))
            if status == 401 or "Invalid" in result or "Locked" in result:
                if "Locked" in result:
                    m = re.search(r"lockTime\s*=\s*(\d+)", json.dumps(data))
                    wait = int(m.group(1)) if m else 60
                    raise RouterError(
                        "الراوتر قفل تسجيل الدخول %d ثانية بسبب محاولات كلمة سر غلط. استنى وبعدين جرب." % wait,
                        "Locked User: %s" % text[:300], "locked")
                if "Duplicated" in text:
                    raise RouterError(
                        "فيه جلسة مفتوحة على الراوتر من المتصفح. اقفل صفحة الراوتر (192.168.1.1) وجرب تاني.",
                        "duplicated login", "duplicated")
                raise RouterError(
                    "كلمة السر غلط. بص على الاستيكر اللي تحت الراوتر واكتب كلمة السر تاني.",
                    "login failed: %s" % text[:300], "auth")
            if "sessionkey" in data:
                self.csrf = data["sessionkey"]
            elif self.csrf is None:
                self.csrf = ""
            self.logged_in = True
            self.last_used = time.time()
            self.last_login_seconds = round(time.time() - started, 1)
            if not self.cookie:
                self.notes.append("الراوتر مش باعت كوكي جلسة. لو الطلبات رجعت 401، ده السبب.")
            return True

    def _decode_response(self, text, status, what):
        """Decrypt a /cgi-bin reply if it is an encrypted envelope, else parse JSON."""
        if not text.strip():
            return {}
        try:
            data = json.loads(text)
        except Exception:
            raise RouterError(
                "رد الراوتر مش JSON (%s). غالباً الفيرموير بتاع WE مش بيدعم الواجهة دي." % what,
                "non-JSON (%s) %s: %s" % (what, status, text[:500]))
        if isinstance(data, dict) and "content" in data and "iv" in data:
            if not self.aes_key:
                raise RouterError(
                    "الراوتر بعت رد مشفر وأنا مش معايا مفتاح التشفير. سجّل الدخول تاني.",
                    "encrypted reply without key")
            try:
                raw = aes_cbc_decrypt(self.aes_key, base64.b64decode(data["iv"]),
                                      base64.b64decode(data["content"]))
                inner = json.loads(raw.decode("utf-8", "replace"))
            except Exception as exc:
                raise RouterError(
                    "مش قادر أفك تشفير رد الراوتر. جرّب تسجيل الدخول تاني.",
                    "decrypt failed: %s" % exc)
            if isinstance(inner, dict) and "sessionkey" in inner:
                self.csrf = inner["sessionkey"]
            return inner
        if isinstance(data, dict) and "sessionkey" in data:
            self.csrf = data["sessionkey"]
        return data

    # -- API calls ---------------------------------------------------------
    def call(self, method, path, payload=None, note="", retry=True):
        with self.lock:
            if not self.logged_in:
                self.login()
            if time.time() - self.last_used > 200:
                # router idle session is about 5 minutes
                self.login(force=True)
            body = None
            if payload is not None:
                plain = json.dumps(payload)
                if self.aes_key:
                    iv = os.urandom(32)
                    enc = aes_cbc_encrypt(self.aes_key, iv, plain.encode("utf-8"))
                    body = json.dumps({
                        "content": base64.b64encode(enc).decode(),
                        "key": "",
                        "iv": base64.b64encode(iv).decode(),
                    })
                else:
                    body = plain
            status, text = self._request(method, path, body, note=note)
            if status in (401, 403) and retry:
                self.login(force=True)
                return self.call(method, path, payload, note + " (بعد إعادة الدخول)", retry=False)
            data = self._decode_response(text, status, path)
            self.last_used = time.time()
            result = str(data.get("result", "")) if isinstance(data, dict) else ""
            if result and result not in ("ZCFG_SUCCESS", "ZCFG_SUCCESS_AND_NO_REPLY", "ok", "SUCCESS"):
                raise RouterError(
                    "الراوتر رفض الطلب (%s)." % result,
                    "%s %s -> %s: %s" % (method, path, status, text[:600]))
            return data

    def dal_get(self, oid):
        data = self.call("GET", "/cgi-bin/DAL?oid=" + oid, note="قراءة " + oid)
        obj = data.get("Object")
        if isinstance(obj, list):
            return obj
        if isinstance(obj, dict):
            return [obj]
        return []

    def dal_write(self, method, oid, obj=None, index=None):
        path = "/cgi-bin/DAL?oid=" + oid
        if index is not None:
            path += "&Index=%s" % index
        note = "%s %s" % (method, oid)
        return self.call(method, path, obj, note=note)

    def probe_oid(self, oid):
        """Return (exists, objects_or_none, error_text)."""
        try:
            objs = self.dal_get(oid)
            return True, objs, ""
        except RouterError as exc:
            return False, None, exc.detail or exc.ar


import http.client as _http_client  # noqa: E402  (used by RouterClient)


# ----------------------------------------------------------------------------
# Devices, type detection, local gigabyte counting, state file
# ----------------------------------------------------------------------------

STATE_DIR = os.path.join(os.path.expanduser("~"), ".router_app")
STATE_FILE = os.path.join(STATE_DIR, "state.json")
SETTINGS_FILE = os.path.join(STATE_DIR, "settings.json")
BACKUP_DIR = os.path.join(STATE_DIR, "backups")

TYPE_LABELS = {
    "phone": "موبايل",
    "computer": "كمبيوتر",
    "tv": "تليفزيون",
    "printer": "طابعة",
    "iot": "جهاز ذكي",
    "router": "راوتر",
    "unknown": "جهاز",
}

TYPE_ICONS = {
    "phone": "📱",
    "computer": "💻",
    "tv": "📺",
    "printer": "🖨️",
    "iot": "💡",
    "router": "📶",
    "unknown": "❓",
}

_TYPE_RULES = [
    ("printer", [r"xerox", r"printer", r"\bhp\b", r"brother", r"canon", r"epson", r"lexmark"]),
    ("tv", [r"atvbox", r"androidtv", r"smart-?tv", r"roku", r"samsung.*tv", r"lg.*tv", r"appletv",
            r"firetv", r"chromecast", r"mi-?box", r"hisense", r"tcl"]),
    ("router", [r"router", r"access ?point", r"repeater", r"mesh", r"tp-?link", r"zyxel"]),
    ("phone", [r"android-?dhcp", r"android", r"iphone", r"ipad", r"galaxy", r"redmi", r"poco",
               r"xiaomi", r"oppo", r"vivo", r"realme", r"infinix", r"tecno", r"honor", r"huawei"]),
    ("computer", [r"msft", r"windows", r"macbook", r"mac-?os", r"linux", r"ubuntu", r"laptop",
                  r"desktop", r"pc-", r"-pc"]),
    ("iot", [r"esp", r"tuya", r"shelly", r"sonoff", r"tapo", r"camera", r"bulb", r"plug",
             r"smart", r"alexa", r"echo", r"google-?home", r"nest"]),
]


def guess_type(vendor_class, hostname, device_name=""):
    hay = " ".join([vendor_class or "", hostname or "", device_name or ""]).lower()
    for kind, patterns in _TYPE_RULES:
        for pat in patterns:
            if re.search(pat, hay):
                return kind
    if vendor_class and vendor_class.strip() not in ("", "*"):
        return "unknown"
    return "unknown"


def human_bytes(num):
    try:
        num = float(num or 0)
    except Exception:
        return "0"
    for unit in ("بايت", "كيلو", "ميجا", "جيجا", "تيرا"):
        if abs(num) < 1024.0 or unit == "تيرا":
            if unit == "بايت":
                return "%d بايت" % int(num)
            return ("%.1f %s" % (num, unit)) if num < 100 else ("%d %s" % (num, unit))
        num /= 1024.0
    return "0"


class Device(object):
    __slots__ = ("mac", "ip", "name", "hostname", "vendor_class", "conn_type",
                 "active", "rx", "tx", "signal", "blocked", "raw")

    def __init__(self, **kw):
        for slot in self.__slots__:
            setattr(self, slot, kw.get(slot))
        self.mac = mac_norm(self.mac or "")
        self.rx = int(self.rx or 0)
        self.tx = int(self.tx or 0)
        self.active = bool(self.active)
        self.name = (self.name or self.hostname or "").strip()
        if not self.name:
            self.name = "جهاز " + (self.mac[-5:] if self.mac else "")

    @property
    def kind(self):
        return guess_type(self.vendor_class, self.hostname, self.name)

    @property
    def kind_label(self):
        return TYPE_LABELS.get(self.kind, "جهاز")

    @property
    def icon(self):
        return TYPE_ICONS.get(self.kind, "❓")

    def to_dict(self):
        return {
            "mac": self.mac, "ip": self.ip or "", "name": self.name,
            "hostname": self.hostname or "", "vendor_class": self.vendor_class or "",
            "conn_type": self.conn_type or "", "active": self.active,
            "rx": self.rx, "tx": self.tx, "signal": self.signal,
            "blocked": bool(self.blocked),
        }


def parse_lanhosts(objects):
    """lanhosts reply is [{wanInfo:..., lanhosts:[...]}]; be tolerant about shape."""
    hosts = []
    for obj in objects or []:
        if not isinstance(obj, dict):
            continue
        if isinstance(obj.get("lanhosts"), list):
            hosts.extend(obj["lanhosts"])
        elif "PhysAddress" in obj or "MACAddress" in obj:
            hosts.append(obj)
    devices = []
    for h in hosts:
        if not isinstance(h, dict):
            continue
        devices.append(Device(
            mac=h.get("PhysAddress") or h.get("MACAddress") or h.get("MacAddress"),
            ip=h.get("IPAddress") or h.get("IP") or "",
            name=h.get("curHostName") or h.get("HostName") or h.get("DeviceName") or h.get("X_ZYXEL_HostName") or "",
            hostname=h.get("HostName") or "",
            vendor_class=h.get("VendorClassID") or h.get("VendorClassId") or "",
            conn_type=h.get("X_ZYXEL_ConnectionType") or h.get("ConnectionType") or "",
            active=h.get("Active") in (True, 1, "1", "true", "True"),
            rx=h.get("X_ZYXEL_BytesReceived") or h.get("BytesReceived") or 0,
            tx=h.get("X_ZYXEL_BytesSent") or h.get("BytesSent") or 0,
            signal=h.get("X_ZYXEL_SignalStrength"),
            blocked=h.get("Internet_Blocking_Enable") in (True, 1, "1"),
            raw=h,
        ))
    return devices


# ----------------------------------------------------------------------------
# Local state: settings + per-device gigabyte counters
# ----------------------------------------------------------------------------

def _ensure_dirs():
    for path in (STATE_DIR, BACKUP_DIR):
        try:
            os.makedirs(path, exist_ok=True)
        except Exception:
            pass


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except Exception:
        return default


def save_json(path, data, private=False):
    _ensure_dirs()
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
    if private:
        try:
            os.chmod(tmp, 0o600)
        except Exception:
            pass
    os.replace(tmp, path)


DEFAULT_SETTINGS = {
    "host": "",
    "scheme": "https",
    "user": "admin",
    "password": "",
    "remember": True,
    "mock": False,
    "port": 0,
    "timeout": 30,
}


USUAL_GATEWAYS = ["192.168.1.1", "192.168.0.1", "192.168.100.1", "10.0.0.1",
                  "172.16.0.1", "192.168.2.1"]


def _hex_le_ip(value):
    """The kernel prints the gateway as little-endian hex: 0101A8C0 -> 192.168.1.1."""
    try:
        raw = bytes.fromhex(value or "")
    except Exception:
        return None
    if len(raw) != 4:
        return None
    return ".".join(str(b) for b in reversed(raw))


def read_default_gateway():
    """(gateway, interface) from /proc/net/route. Android may hide this file."""
    try:
        with open("/proc/net/route", "r") as fh:
            lines = fh.read().splitlines()[1:]
    except Exception:
        return None, None
    for line in lines:
        parts = line.split()
        if len(parts) < 4:
            continue
        iface, dest, gw, flags = parts[0], parts[1], parts[2], parts[3]
        if dest == "00000000" and gw != "00000000":
            ip = _hex_le_ip(gw)
            if ip and ip != "0.0.0.0":
                return ip, iface
    return None, None


def phone_ip():
    """The phone's own address on the wifi, without sending any packet."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect(("8.8.8.8", 80))
        return sock.getsockname()[0]
    except Exception:
        return None
    finally:
        try:
            sock.close()
        except Exception:
            pass


def detect_network():
    ip = phone_ip()
    gateway, iface = read_default_gateway()
    candidates = []

    def add(value):
        if value and value not in candidates:
            candidates.append(value)

    add(gateway)
    if ip and ip.count(".") == 3 and not ip.startswith("127."):
        add(".".join(ip.split(".")[:3] + ["1"]))
    for guess in USUAL_GATEWAYS:
        add(guess)
    return {"ip": ip or "", "gateway": gateway or "", "iface": iface or "",
            "candidates": candidates}


def port_open(host, port, timeout=1.2):
    try:
        sock = socket.create_connection((host, port), timeout=timeout)
        sock.close()
        return True
    except Exception:
        return False


def scan_hosts(hosts, timeout=1.2):
    """Check 443/80 on several addresses at once. Fast, a couple of seconds at most."""
    results = {}
    lock = threading.Lock()

    def work(host):
        found = {"443": port_open(host, 443, timeout), "80": port_open(host, 80, timeout)}
        with lock:
            results[host] = found

    threads = [threading.Thread(target=work, args=(h,), daemon=True) for h in hosts]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout + 1.5)
    return results


class Store(object):
    """Everything the app remembers on the phone."""

    def __init__(self, state_file=STATE_FILE, settings_file=SETTINGS_FILE):
        self.state_file = state_file
        self.settings_file = settings_file
        _ensure_dirs()
        self.settings = dict(DEFAULT_SETTINGS)
        self.settings.update(load_json(settings_file, {}) or {})
        self.state = load_json(state_file, {}) or {}
        self.state.setdefault("devices", {})
        self.state.setdefault("meta", {})
        self.lock = threading.RLock()

    # settings
    def save_settings(self):
        save_json(self.settings_file, self.settings, private=True)

    # devices
    def device_state(self, mac, create=True):
        with self.lock:
            devs = self.state["devices"]
            if mac not in devs:
                if not create:
                    return None
                devs[mac] = {
                    "total_rx": 0, "total_tx": 0,
                    "last_rx": None, "last_tx": None,
                    "limit_gb": 0, "blocked_by_app": False,
                    "name": "", "kind": "", "ip": "",
                    "first_seen": time.time(), "last_seen": 0,
                    "limit_down_mbps": 0, "limit_up_mbps": 0,
                    "priority": False,
                }
            return devs[mac]

    def save_state(self):
        save_json(self.state_file, self.state)

    def add_usage(self, devices):
        """Add counter deltas. Handles router reboot (counters go back to zero)."""
        changed = False
        with self.lock:
            for dev in devices:
                if not dev.mac:
                    continue
                st = self.device_state(dev.mac)
                if dev.name and dev.name != st.get("name"):
                    st["name"] = dev.name
                    changed = True
                if dev.ip and dev.ip != st.get("ip"):
                    st["ip"] = dev.ip
                st["kind"] = dev.kind
                st["last_seen"] = time.time()
                for total_key, last_key, value in (("total_rx", "last_rx", dev.rx),
                                                   ("total_tx", "last_tx", dev.tx)):
                    last = st.get(last_key)
                    if last is None:
                        st[last_key] = value
                        continue
                    if value >= last:
                        delta = value - last
                    else:
                        delta = value  # counters restarted (router reboot / reconnect)
                        self.state["meta"]["last_reset_seen"] = time.time()
                    st[total_key] = int(st.get(total_key, 0) + delta)
                    st[last_key] = value
                    changed = True
        if changed:
            self.save_state()
        return changed

    def reset_device_usage(self, mac):
        with self.lock:
            st = self.device_state(mac)
            st["total_rx"] = 0
            st["total_tx"] = 0
            st["last_rx"] = None
            st["last_tx"] = None
            st["blocked_by_app"] = False
        self.save_state()

    def usage_gb(self, mac):
        st = self.device_state(mac, create=False)
        if not st:
            return 0.0
        return (st.get("total_rx", 0) + st.get("total_tx", 0)) / (1024.0 ** 3)

    def over_limit(self, mac):
        st = self.device_state(mac, create=False)
        if not st or not st.get("limit_gb"):
            return False
        return self.usage_gb(mac) >= float(st["limit_gb"])


# ----------------------------------------------------------------------------
# Router capabilities: which QoS / parental-control objects exist
# ----------------------------------------------------------------------------

QOS_OIDS = ["qos_general", "qos_queue", "qos_class", "qos_shaper", "qos_policer", "qos"]


class Capabilities(object):
    def __init__(self):
        self.oids = {}
        self.checked = False
        self.errors = {}
        self.qos_fields = {}

    def as_dict(self):
        return {"oids": self.oids, "errors": self.errors, "qos_fields": self.qos_fields,
                "checked": self.checked}

    def has(self, oid):
        return bool(self.oids.get(oid))


FIELD_PATTERNS = {
    "rate": [r"(?i)^ratelimit$", r"(?i)^rate$", r"(?i)ratelimit", r"(?i)shapingrate",
             r"(?i)^up(stream)?rate$", r"(?i)bandwidth", r"(?i)rate_limit",
             r"(?i)committedrate", r"(?i)peakrate", r"(?i)^cir$"],
    "priority": [r"(?i)^priority$", r"(?i)^prio$", r"(?i)priority"],
    "enable": [r"(?i)^enable$", r"(?i)^active$", r"(?i)^qosenable$", r"(?i)^pcpenable$"],
    "name": [r"(?i)^name$", r"(?i)^queuename$", r"(?i)^classname$", r"(?i)^pcpname$",
             r"(?i)^description$"],
    "mac": [r"(?i)^sourcemacaddress$", r"(?i)^srcmac$", r"(?i)^sourcemac$",
            r"(?i)^macaddresslist$", r"(?i)^macaddress$", r"(?i)mac"],
    "queue_ref": [r"(?i)^queue$", r"(?i)^targetqueue$", r"(?i)^queueindex$", r"(?i)queue"],
    "policer_ref": [r"(?i)^policer$", r"(?i)^targetpolicer$", r"(?i)policer"],
    "index": [r"(?i)^index$", r"(?i)^iid$"],
    "weight": [r"(?i)^weight$"],
    "interface": [r"(?i)^interface$", r"(?i)^ifname$"],
}


def find_field(objects, kind):
    """Find the most likely key name for a semantic field across a list of dicts."""
    keys = {}
    for obj in objects or []:
        if isinstance(obj, dict):
            for key, value in obj.items():
                keys.setdefault(key, []).append(value)
    for pattern in FIELD_PATTERNS.get(kind, []):
        for key in keys:
            if re.search(pattern, key):
                return key
    return None


# ----------------------------------------------------------------------------
# Control engine: speed limits, gaming priority, blocking
# ----------------------------------------------------------------------------

ALL_DAYS = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]


def short_tag(mac):
    return re.sub(r"[^0-9A-F]", "", mac or "").upper()[-8:]


class Controller(object):
    def __init__(self, client, store):
        self.client = client
        self.store = store
        self.caps = Capabilities()
        self._last_devices = []

    # -- discovery ---------------------------------------------------------
    def probe(self, force=False):
        if self.caps.checked and not force:
            return self.caps
        caps = Capabilities()
        for oid in ["lanhosts", "paren_ctl"] + QOS_OIDS:
            ok, objs, err = self.client.probe_oid(oid)
            caps.oids[oid] = {"exists": ok, "count": len(objs or [])}
            if not ok:
                caps.errors[oid] = err
            elif objs:
                caps.oids[oid]["keys"] = sorted({k for o in objs if isinstance(o, dict) for k in o})[:40]
        if caps.has("qos_queue"):
            objs = self.client.dal_get("qos_queue")
            caps.qos_fields["queue"] = {k: find_field(objs, k) for k in ("rate", "priority", "enable", "name", "index")}
        if caps.has("qos_class"):
            objs = self.client.dal_get("qos_class")
            caps.qos_fields["class"] = {k: find_field(objs, k) for k in
                                        ("mac", "queue_ref", "policer_ref", "enable", "name", "index")}
        if caps.has("qos_policer"):
            objs = self.client.dal_get("qos_policer")
            caps.qos_fields["policer"] = {k: find_field(objs, k) for k in
                                          ("rate", "enable", "name", "index", "priority")}
        caps.checked = True
        self.caps = caps
        return caps

    def devices(self):
        objs = self.client.dal_get("lanhosts")
        devices = parse_lanhosts(objs)
        self._last_devices = devices
        self.store.add_usage(devices)
        return devices

    def device_by_mac(self, mac):
        mac = mac_norm(mac)
        for dev in self._last_devices or self.devices():
            if dev.mac == mac:
                return dev
        return None

    # -- backup ------------------------------------------------------------
    def backup(self, reason):
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        data = {"reason": reason, "time": stamp, "oids": {}}
        for oid in ["paren_ctl"] + QOS_OIDS:
            try:
                data["oids"][oid] = self.client.dal_get(oid)
            except RouterError:
                continue
        _ensure_dirs()
        path = os.path.join(BACKUP_DIR, "backup-%s.json" % stamp)
        save_json(path, data)
        keep = sorted(os.listdir(BACKUP_DIR))[-5:]
        for name in os.listdir(BACKUP_DIR):
            if name not in keep:
                try:
                    os.remove(os.path.join(BACKUP_DIR, name))
                except Exception:
                    pass
        return path

    # -- QoS helpers -------------------------------------------------------
    def _qos_objects(self, oid):
        try:
            return self.client.dal_get(oid)
        except RouterError:
            return []

    def _find_named(self, objects, name, name_field):
        for obj in objects:
            if isinstance(obj, dict) and str(obj.get(name_field, "")) == name:
                return obj
        return None

    def _index_of(self, obj, index_field):
        for key in (index_field or "Index", "Index", "index"):
            if key and key in obj:
                try:
                    return int(obj[key])
                except Exception:
                    return obj[key]
        return None

    def _queue_for_device(self, mac, create=True):
        """Return (queue_object, queue_index, created) for this device's queue."""
        caps = self.probe()
        if not caps.has("qos_queue"):
            raise RouterError(
                "الراوتر ده مش بيوفر صفحات تحديد السرعة اللي التطبيق بيعرف يكتب فيها.",
                "qos_queue missing; errors=%s" % caps.errors.get("qos_queue"))
        fields = caps.qos_fields.get("queue", {})
        if not fields.get("rate") or not fields.get("name"):
            raise RouterError(
                "لقيت إعدادات السرعة في الراوتر بس بأسماء غريبة مش عارف أعدلها بأمان. ابعتلي صورة شاشة التشخيص.",
                "queue fields=%s" % fields)
        queues = self._qos_objects("qos_queue")
        tag = "APP-" + short_tag(mac)
        name_field = fields["name"]
        found = self._find_named(queues, tag, name_field)
        if found:
            return found, self._index_of(found, fields.get("index")), False
        if not create:
            return None, None, False
        template = {}
        for obj in queues:
            if isinstance(obj, dict):
                template = dict(obj)
                break
        if not template:
            raise RouterError("مفيش قائمة انتظار في الراوتر أعمل عليها نسخة.",
                              "qos_queue empty")
        new = dict(template)
        for key in list(new.keys()):
            if re.match(r"(?i)^(index|iid)$", key):
                new.pop(key, None)
        new[name_field] = tag
        if fields.get("enable"):
            new[fields["enable"]] = True
        if fields.get("rate"):
            new[fields["rate"]] = 1000
        self.backup("قبل إنشاء حد سرعة")
        self.client.dal_write("POST", "qos_queue", new)
        queues = self._qos_objects("qos_queue")
        found = self._find_named(queues, tag, name_field)
        if not found:
            raise RouterError(
                "الراوتر قبل الطلب بس مش لاقي القائمة الجديدة بعد القراءة. مش هكمل عشان مانبوظش حاجة.",
                "queue create not visible")
        return found, self._index_of(found, fields.get("index")), True

    def _class_for_device(self, mac, queue_index=None, policer_index=None):
        caps = self.probe()
        if not caps.has("qos_class"):
            raise RouterError(
                "الراوتر مش بيوفر ربط الجهاز بالقائمة (Classification) بشكل أعرفه.",
                "qos_class missing")
        fields = caps.qos_fields.get("class", {})
        if not fields.get("mac"):
            raise RouterError(
                "مش لاقي خانة عنوان الجهاز (MAC) في إعدادات الراوتر.",
                "class fields=%s" % fields)
        classes = self._qos_objects("qos_class")
        name_field = fields.get("name") or "Index"
        tag = "APP-" + short_tag(mac)
        for obj in classes:
            if not isinstance(obj, dict):
                continue
            value = str(obj.get(fields["mac"], ""))
            if mac in mac_norm(value) or mac.replace(":", "").upper() in re.sub(r"[^0-9A-Fa-f]", "", value).upper():
                return obj, self._index_of(obj, fields.get("index")), False
        template = {}
        for obj in classes:
            if isinstance(obj, dict):
                template = dict(obj)
                break
        if not template:
            raise RouterError("مفيش قاعدة تصنيف في الراوتر أعمل عليها نسخة.", "qos_class empty")
        new = dict(template)
        for key in list(new.keys()):
            if re.match(r"(?i)^(index|iid)$", key):
                new.pop(key, None)
        if fields.get("name"):
            new[name_field] = tag
        new[fields["mac"]] = mac
        if queue_index is not None and fields.get("queue_ref"):
            new[fields["queue_ref"]] = queue_index
        if policer_index is not None and fields.get("policer_ref"):
            new[fields["policer_ref"]] = policer_index
        if fields.get("enable"):
            new[fields["enable"]] = True
        self.backup("قبل إنشاء قاعدة تصنيف")
        self.client.dal_write("POST", "qos_class", new)
        classes = self._qos_objects("qos_class")
        for obj in classes:
            if isinstance(obj, dict) and str(obj.get(name_field, "")) == tag:
                return obj, self._index_of(obj, fields.get("index")), True
        raise RouterError("الراوتر قبل الطلب بس القاعدة مش ظاهرة بعد القراءة.",
                          "class create not visible")

    def _put_object(self, oid, obj, index):
        caps = self.caps
        body = dict(obj)
        self.backup("قبل تعديل %s" % oid)
        self.client.dal_write("PUT", oid, body, index=index)
        return body

    def set_upload_limit(self, mac, kbps):
        """Upload shaping: queue rate + classification by MAC."""
        mac = mac_norm(mac)
        caps = self.probe()
        fields = caps.qos_fields.get("queue", {})
        queue, qindex, created = self._queue_for_device(mac)
        if kbps:
            if not fields.get("rate"):
                raise RouterError("مش لاقي خانة السرعة في قائمة الانتظار.", "no rate field")
            queue[fields["rate"]] = int(kbps)
            if fields.get("enable"):
                queue[fields["enable"]] = True
            self._put_object("qos_queue", queue, qindex)
        cls, cindex, ccreated = self._class_for_device(mac, queue_index=qindex)
        if not ccreated and caps.qos_fields.get("class", {}).get("queue_ref"):
            key = caps.qos_fields["class"]["queue_ref"]
            if str(cls.get(key)) != str(qindex):
                cls[key] = qindex
                self._put_object("qos_class", cls, cindex)
        # verify by reading back
        queues = self._qos_objects("qos_queue")
        got = self._find_named(queues, "APP-" + short_tag(mac), fields.get("name") or "Name")
        actual = got.get(fields.get("rate")) if got else None
        return {"queue_index": qindex, "class_index": cindex, "verified_rate": actual,
                "created_queue": created, "created_class": ccreated}

    def set_download_limit(self, mac, kbps):
        """Download cap needs a policer; the firmware may not expose it."""
        mac = mac_norm(mac)
        caps = self.probe()
        if not caps.has("qos_policer"):
            raise RouterError(
                "الفيرموير ده مش بيوفر حد للتحميل (Policer). حد السرعة اللي التطبيق بيعمله بيأثر على الرفع بس.",
                "no qos_policer")
        pf = caps.qos_fields.get("policer", {})
        cf = caps.qos_fields.get("class", {})
        if not pf.get("rate"):
            raise RouterError("إعدادات حد التحميل موجودة بس بأسماء مش مفهومة. صوّر شاشة التشخيص.",
                              "policer fields=%s" % pf)
        if not cf.get("policer_ref"):
            raise RouterError("مفيش ربط بين الجهاز وحد التحميل في الراوتر ده.",
                              "no policer ref in class: %s" % cf)
        policers = self._qos_objects("qos_policer")
        tag = "APP-" + short_tag(mac)
        name_field = pf.get("name") or "Name"
        pol = self._find_named(policers, tag, name_field)
        if pol:
            pindex = self._index_of(pol, pf.get("index"))
            pol[pf["rate"]] = int(kbps)
            if pf.get("enable"):
                pol[pf["enable"]] = True
            self._put_object("qos_policer", pol, pindex)
            created = False
        else:
            template = {}
            for obj in policers:
                if isinstance(obj, dict):
                    template = dict(obj)
                    break
            if not template:
                raise RouterError("مفيش حد تحميل جاهز أعمل عليه نسخة.", "policer empty")
            new = dict(template)
            for key in list(new.keys()):
                if re.match(r"(?i)^(index|iid)$", key):
                    new.pop(key, None)
            new[name_field] = tag
            new[pf["rate"]] = int(kbps)
            if pf.get("enable"):
                new[pf["enable"]] = True
            self.backup("قبل إنشاء حد تحميل")
            self.client.dal_write("POST", "qos_policer", new)
            policers = self._qos_objects("qos_policer")
            pol = self._find_named(policers, tag, name_field)
            if not pol:
                raise RouterError("الراوتر قبل الطلب بس حد التحميل مش ظاهر بعد القراءة.",
                                  "policer create not visible")
            pindex = self._index_of(pol, pf.get("index"))
            created = True
        cls, cindex, ccreated = self._class_for_device(mac, policer_index=pindex)
        return {"policer_index": pindex, "class_index": cindex, "created": created or ccreated}

    def set_priority(self, mac, on):
        mac = mac_norm(mac)
        caps = self.probe()
        fields = caps.qos_fields.get("queue", {})
        if not fields.get("priority"):
            raise RouterError(
                "الراوتر ده مش بيوفر أولوية للجهاز بشكل أعرفه.",
                "no priority field: %s" % fields)
        queue, qindex, created = self._queue_for_device(mac)
        queues = self._qos_objects("qos_queue")
        values = []
        for obj in queues:
            if isinstance(obj, dict):
                try:
                    values.append(int(obj.get(fields["priority"])))
                except Exception:
                    pass
        best = min(values) if values else 1
        queue[fields["priority"]] = best if on else (max(values) if values else 8)
        self._put_object("qos_queue", queue, qindex)
        queues = self._qos_objects("qos_queue")
        got = self._find_named(queues, "APP-" + short_tag(mac), fields.get("name") or "Name")
        return {"priority_value": got.get(fields["priority"]) if got else None,
                "created_queue": created}

    # -- blocking ----------------------------------------------------------
    def _paren_profiles(self):
        objs = self._qos_objects("paren_ctl")
        global_obj = objs[0] if objs and isinstance(objs[0], dict) and "PrentalCtlEnable" in objs[0] else {}
        profiles = [o for o in objs[1:] if isinstance(o, dict)] if global_obj else [o for o in objs if isinstance(o, dict)]
        return global_obj, profiles

    def block(self, mac):
        mac = mac_norm(mac)
        tag = "APP-BLOCK-" + short_tag(mac)
        global_obj, profiles = self._paren_profiles()
        if not global_obj and not profiles:
            raise RouterError("الراوتر مش بيوفر التحكم في الأجهزة (Parental Control).", "no paren_ctl")
        for prof in profiles:
            macs = mac_norm(prof.get("MACAddressList", ""))
            if tag == str(prof.get("pcpName", "")) or (mac and mac in macs):
                if prof.get("pcpEnable") in (True, 1, "1"):
                    return {"how": "paren_ctl", "index": prof.get("Index"), "already": True}
                prof["pcpEnable"] = True
                self.backup("قبل تفعيل حجب")
                self.client.dal_write("PUT", "paren_ctl", prof, index=prof.get("Index"))
                return {"how": "paren_ctl", "index": prof.get("Index"), "already": False}
        self.backup("قبل إنشاء حجب")
        if global_obj and global_obj.get("PrentalCtlEnable") in (False, 0, "0"):
            try:
                self.client.dal_write("PUT", "paren_ctl", {"PrentalCtlEnable": "1"})
            except RouterError:
                pass
        new = {
            "pcpEnable": True,
            "pcpName": tag,
            "MACAddressList": mac,
            "Days": list(ALL_DAYS),
            "TimeRangeList": "00:00-24:00",
            "NetworkServiceList": "",
            "URLFilter": "",
            "ServicePolicy": "Block",
            "UrlPolicy": "Block",
            "WebRedirect": False,
        }
        self.client.dal_write("POST", "paren_ctl", new)
        global_obj, profiles = self._paren_profiles()
        for prof in profiles:
            if tag == str(prof.get("pcpName", "")):
                return {"how": "paren_ctl", "index": prof.get("Index"), "already": False}
        raise RouterError(
            "الراوتر قبل أمر الحجب بس مش ظاهر في القايمة بعد القراءة. اتأكد من صفحة الراوتر.",
            "block profile not visible")

    def unblock(self, mac):
        mac = mac_norm(mac)
        tag = "APP-BLOCK-" + short_tag(mac)
        global_obj, profiles = self._paren_profiles()
        removed = []
        for prof in profiles:
            macs = mac_norm(prof.get("MACAddressList", ""))
            if tag == str(prof.get("pcpName", "")) or (mac and mac in macs):
                index = prof.get("Index")
                if index is not None:
                    self.backup("قبل فك الحجب")
                    self.client.dal_write("DELETE", "paren_ctl", index=index)
                    removed.append(index)
        return {"removed": removed}

    # -- cap enforcement ---------------------------------------------------
    def enforce_caps(self, devices=None):
        """Block devices that went over their GB cap. Returns list of blocked MACs."""
        devices = devices if devices is not None else self._last_devices
        blocked = []
        for dev in devices or []:
            if not dev.mac:
                continue
            st = self.store.device_state(dev.mac, create=False)
            if not st or not st.get("limit_gb"):
                continue
            if st.get("blocked_by_app"):
                continue
            if self.store.usage_gb(dev.mac) >= float(st["limit_gb"]):
                try:
                    self.block(dev.mac)
                    st["blocked_by_app"] = True
                    self.store.save_state()
                    blocked.append(dev.mac)
                except RouterError as exc:
                    st["block_error"] = exc.ar
                    self.store.save_state()
        return blocked


# ----------------------------------------------------------------------------
# Mock router: same protocol, fake data. Used for testing and for the demo mode.
# ----------------------------------------------------------------------------

MOCK_PRIVATE_PEM = """-----BEGIN PRIVATE KEY-----
MIIEvQIBADANBgkqhkiG9w0BAQEFAASCBKcwggSjAgEAAoIBAQD0AsMrQC3sUhTP
VWDxYBprWGJJ77OVG4iNhXDsOJt0B2MBvUx5OCQdgyJXKDNWvbxpGWpzQIkES5t4
yjeXsRmfIn/vVaEMMfCBk8GzKbMgWiUOwXPQ+vqWAnKs0IlO5gNWke/3kMYSPJU4
gMq+qFhq1Cfab20bZt5JrxJcsh/Yow2L67vUaWavY+1eopDdu0Knh+Ay949X5VzX
ZCBmboCUEj4bZDekDvBJmxY8LcNmQgtV6SVc34KrRtEVBZNa8JCNxyn4m2GmLhyq
Oafke5vG3f+hswwLnrFZD5zrW9tlSLhOiZvbEGEcfaq1M/pqCg1JH39tnTotQ4XP
VLJ3aa57AgMBAAECggEAUrwBCtAnAgLOtYIAbbclHhKIuQMCQ+NjCIEfSajj5JKA
ml1h6ZQEgtEsupqR1a5djNEmS8+s5XzxSSJfeRp+UnuzHyZMhcMFBhpgSewwpR6L
hBZJu6jtgCFyWnAWrl7E8PxofetjjVlnSxI4LC8OU6J9pM21E95sLlWjBzUKITx2
Y4Sr2f/D38jzohmwFIgTz+jRrcmMvFNdzatniKBncI0mFM1wcma3g9wmGRbz2kHO
B/wNd7kQnmnnMUXzOsORc3N80QtrCnGB+QZ2lmnMIyGRqOG3kiqwg6TyU4GZxbzq
neCBO1NW2yhRSNZZjEtSHFCsToRYMgwlwdpO0jZ1oQKBgQD3iBz1CKMI40z83CGq
kHWaj1Vx9mErcbRy680rvOnJ4j356iqi20ZgsshL3EKj5otu/lqVSNDu0yJICGe0
yX8/NUZbfw3Sfb0xn61Lx9Y2QHhRV25gOcZzdy311nzCrAlib1WnJQ1aUK5fCrdu
Q0C5sjYt6SaGNpLAKEl7dG0e0QKBgQD8W9AqkYftD72jY9rcttKD9FZnHCSJjNAU
0pxMh5o13CM+mveB6lRjRi7OamnFIOztW4fRahkyEx9SL51eRCFIDGAhhVvhmem6
77klHSMUkgB5dnrntI5l7JoTRzHG5nJJgEh2HNmVsT29IYKpFXvkRRJBbrSJm/kc
xYPfzlWDiwKBgDDTMVsH5Bi5tRLfXOim6/ubsC/1eD84g25zopmw/rBqpuznypcr
B1vFiAqmnKJ1tCUlmLp/jW6+SLHKrqITaL0QBhvAGPrfAHWMWINtHIzA9Lqes0/Z
tZJK/M7UCvHfO06mRU/d2B9rcKmglIP0Ug0O4O73YTjyBMpQaAYo9ekxAoGBAPgT
paKDJ9UCGVFKczdvvaicBGgeQUi6lT8y/xU4ZH835anAmzkqS0TAFHk0IL/5qw92
YCCcJSKVq7+WMSQe43y5NbMeLwGq1RrAWAhFCVxKXo8Iyq+GTkmh+qCi5yr5FTZu
Fk2N9NNzxhZrn89p4D25LMYH9xAjtRL0k7vqUSQbAoGAGzdw1WaoaR1loSbQzAAh
s0/stuii2nyrFM89A+Q5//iviv0h+NmrAuglrRK42EOLaGhWFqXC6qmabgLY8uXO
lzzHzbrZeE3S7V6mBBO+ZuK44kL4qC+pXndyYbSHSDqzKgogSoUO25HxSIf0l6rT
PqKdKQ1Ec3DbObGQ6f/ARiU=
-----END PRIVATE KEY-----"""

MOCK_PUBLIC_PEM = """-----BEGIN PUBLIC KEY-----
MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEA9ALDK0At7FIUz1Vg8WAa
a1hiSe+zlRuIjYVw7DibdAdjAb1MeTgkHYMiVygzVr28aRlqc0CJBEubeMo3l7EZ
nyJ/71WhDDHwgZPBsymzIFolDsFz0Pr6lgJyrNCJTuYDVpHv95DGEjyVOIDKvqhY
atQn2m9tG2beSa8SXLIf2KMNi+u71Glmr2PtXqKQ3btCp4fgMvePV+Vc12QgZm6A
lBI+G2Q3pA7wSZsWPC3DZkILVeklXN+Cq0bRFQWTWvCQjccp+Jthpi4cqjmn5Hub
xt3/obMMC56xWQ+c61vbZUi4Tomb2xBhHH2qtTP6agoNSR9/bZ06LUOFz1Syd2mu
ewIDAQAB
-----END PUBLIC KEY-----"""


def _pkcs8_numbers(pem_text):
    body = re.sub(r"-----[^-]+-----", "", pem_text)
    body = re.sub(r"\s+", "", body)
    der = base64.b64decode(body)
    tag, seq, _ = _der_read(der, 0)
    i = 0
    tag, version, i = _der_read(seq, i)
    tag, alg, i = _der_read(seq, i)
    tag, octets, i = _der_read(seq, i)
    tag, inner, _ = _der_read(octets, 0)
    values = []
    j = 0
    while j < len(inner):
        t, v, j = _der_read(inner, j)
        values.append(v)
    n = int.from_bytes(values[1], "big")
    e = int.from_bytes(values[2], "big")
    d = int.from_bytes(values[3], "big")
    return n, e, d


MOCK_HOSTS = [
    {"Active": True, "curHostName": "Sherif-Poco", "HostName": "Sherif-Poco",
     "IPAddress": "192.168.1.34", "PhysAddress": "A4:B1:C2:11:22:33",
     "X_ZYXEL_ConnectionType": "Wi-Fi 5GHz", "VendorClassID": "android-dhcp-14",
     "X_ZYXEL_SignalStrength": 4, "X_ZYXEL_BytesReceived": 4211223344,
     "X_ZYXEL_BytesSent": 512334455, "Internet_Blocking_Enable": False},
    {"Active": True, "curHostName": "Mama-A12", "HostName": "Mama-A12",
     "IPAddress": "192.168.1.41", "PhysAddress": "A4:B1:C2:44:55:66",
     "X_ZYXEL_ConnectionType": "Wi-Fi 2.4GHz", "VendorClassID": "android-dhcp-13",
     "X_ZYXEL_SignalStrength": 3, "X_ZYXEL_BytesReceived": 812334455,
     "X_ZYXEL_BytesSent": 91223344, "Internet_Blocking_Enable": False},
    {"Active": True, "curHostName": "DESKTOP-7K2M", "HostName": "DESKTOP-7K2M",
     "IPAddress": "192.168.1.52", "PhysAddress": "3C:7C:3F:AA:BB:CC",
     "X_ZYXEL_ConnectionType": "Ethernet", "VendorClassID": "MSFT 5.0",
     "X_ZYXEL_BytesReceived": 12887334551, "X_ZYXEL_BytesSent": 3311224455,
     "Internet_Blocking_Enable": False},
    {"Active": True, "curHostName": "Xerox-3020", "HostName": "",
     "IPAddress": "192.168.1.60", "PhysAddress": "00:15:99:12:34:56",
     "X_ZYXEL_ConnectionType": "Wi-Fi 2.4GHz", "VendorClassID": "XEROX Network Printer",
     "X_ZYXEL_SignalStrength": 2, "X_ZYXEL_BytesReceived": 3311223,
     "X_ZYXEL_BytesSent": 912334, "Internet_Blocking_Enable": False},
    {"Active": True, "curHostName": "Living-TV", "HostName": "Living-TV",
     "IPAddress": "192.168.1.71", "PhysAddress": "D8:47:32:65:43:21",
     "X_ZYXEL_ConnectionType": "Wi-Fi 5GHz", "VendorClassID": "atvbox-4403-czsk",
     "X_ZYXEL_SignalStrength": 5, "X_ZYXEL_BytesReceived": 33112233445,
     "X_ZYXEL_BytesSent": 1211223344, "Internet_Blocking_Enable": False},
    {"Active": True, "curHostName": "Tapo-Cam", "HostName": "Tapo-Cam",
     "IPAddress": "192.168.1.80", "PhysAddress": "5C:E9:31:77:88:99",
     "X_ZYXEL_ConnectionType": "Wi-Fi 2.4GHz", "VendorClassID": "tapo-camera",
     "X_ZYXEL_SignalStrength": 3, "X_ZYXEL_BytesReceived": 221122334,
     "X_ZYXEL_BytesSent": 44112233, "Internet_Blocking_Enable": False},
    {"Active": False, "curHostName": "Old-Laptop", "HostName": "Old-Laptop",
     "IPAddress": "", "PhysAddress": "70:1C:E7:12:34:56",
     "X_ZYXEL_ConnectionType": "Wi-Fi 2.4GHz", "VendorClassID": "MSFT 5.0",
     "X_ZYXEL_SignalStrength": 0, "X_ZYXEL_BytesReceived": 0,
     "X_ZYXEL_BytesSent": 0, "Internet_Blocking_Enable": False},
]

MOCK_QUEUES = [
    {"Index": 1, "Enable": True, "Name": "Default", "Interface": "WAN", "Priority": 8,
     "Weight": 0, "RateLimit": 0, "ShapingRate": 0},
    {"Index": 2, "Enable": True, "Name": "Voice", "Interface": "WAN", "Priority": 1,
     "Weight": 0, "RateLimit": 512, "ShapingRate": 0},
]

MOCK_CLASSES = [
    {"Index": 1, "Enable": True, "ClassName": "Default", "SourceMacAddress": "",
     "Queue": 1, "Policer": 0, "Order": 1},
]

MOCK_POLICERS = [
    {"Index": 1, "Enable": True, "Name": "Default-Policer", "CommittedRate": 0,
     "CommittedBurstSize": 0, "MeterType": "Byte", "Action": "Drop"},
]

MOCK_PARENTAL = [
    {"PrentalCtlEnable": False, "MaxLenPrentalCtlPrf": 12},
]


class MockRouter(object):
    """Threaded fake router that speaks the same encrypted protocol."""

    def __init__(self, port=0, password="testpass", model="VMG3625-T50B",
                 firmware="V5.50(ABPM.5)b2_20230619", api_present=True, delay=0):
        import http.server
        self.password = password
        self.model = model
        self.firmware = firmware
        self.api_present = api_present
        self.delay = delay
        self.lock = threading.Lock()
        self.session = None
        self.fails = 0
        self.n, self.e, self.d = _pkcs8_numbers(MOCK_PRIVATE_PEM)
        self.hosts = [dict(h) for h in MOCK_HOSTS]
        self.queues = [dict(q) for q in MOCK_QUEUES]
        self.classes = [dict(c) for c in MOCK_CLASSES]
        self.policers = [dict(p) for p in MOCK_POLICERS]
        self.parental = [dict(p) for p in MOCK_PARENTAL]
        self.requests = []
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", port), self._handler())
        self.port = self.server.server_address[1]
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    def start(self):
        self.thread.start()
        return self

    def stop(self):
        try:
            self.server.shutdown()
            self.server.server_close()
        except Exception:
            pass

    # -- helpers -----------------------------------------------------------
    def _enc(self, text, key):
        iv = os.urandom(32)
        enc = aes_cbc_encrypt(key, iv, text.encode("utf-8"))
        return {"content": base64.b64encode(enc).decode(), "iv": base64.b64encode(iv).decode()}

    def _dec(self, envelope, key):
        data = json.loads(envelope) if isinstance(envelope, str) else envelope
        raw = aes_cbc_decrypt(key, base64.b64decode(data["iv"]), base64.b64decode(data["content"]))
        return raw.decode("utf-8")

    def _handler(self):
        mock = self
        import http.server

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *args):
                pass

            def _send(self, code, obj, extra=None):
                if mock.delay:
                    time.sleep(mock.delay)
                body = json.dumps(obj).encode("utf-8") if not isinstance(obj, bytes) else obj
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                for key, value in (extra or {}).items():
                    self.send_header(key, value)
                self.end_headers()
                try:
                    self.wfile.write(body)
                except Exception:
                    pass

            def _body(self):
                length = int(self.headers.get("Content-Length") or 0)
                return self.rfile.read(length).decode("utf-8", "replace") if length else ""

            def do_GET(self):
                path = self.path.split("&")[0]
                if not mock.api_present:
                    return self._send(404, b"<html><body>404 Not Found</body></html>")
                if path == "/getBasicInformation":
                    return self._send(200, {"result": "ZCFG_SUCCESS", "ModelName": mock.model,
                                            "SoftwareVersion": mock.firmware, "CurrentLanguage": "en"})
                if path in ("/getRSAPublickKey", "/getRSAPublicKey"):
                    return self._send(200, {"result": "ZCFG_SUCCESS", "RSAPublicKey": MOCK_PUBLIC_PEM})
                if path.startswith("/cgi-bin/"):
                    return self._authed("GET", path, "")
                return self._send(404, {"result": "ZCFG_NOT_FOUND"})

            def do_POST(self):
                return self._write("POST")

            def do_PUT(self):
                return self._write("PUT")

            def do_DELETE(self):
                return self._write("DELETE")

            def _write(self, method):
                path = self.path.split("&")[0]
                body = self._body()
                if not mock.api_present:
                    return self._send(404, b"<html><body>404 Not Found</body></html>")
                if path == "/UserLogin":
                    return self._login(body)
                if path.startswith("/cgi-bin/"):
                    return self._authed(method, path, body)
                return self._send(404, {"result": "ZCFG_NOT_FOUND"})

            def _login(self, body):
                with mock.lock:
                    try:
                        env = json.loads(body)
                        aes_key = rsa_decrypt_pkcs1(mock.n, mock.d, base64.b64decode(env["key"]))
                        aes_key = base64.b64decode(aes_key)
                        if len(aes_key) != 32:
                            raise ValueError("aes key not 32 bytes")
                        inner = json.loads(mock._dec(env, aes_key))
                    except Exception as exc:
                        return self._send(400, {"result": "bad envelope: %s" % exc})
                    if mock.fails >= 3:
                        return self._send(401, {"result": "Locked User", "replyMsg": "lockTime=30"})
                    if inner.get("Input_Account") != "admin" or \
                            base64.b64decode(inner.get("Input_Passwd", "")).decode() != mock.password:
                        mock.fails += 1
                        return self._send(401, {"result": "Invalid Username or Password"})
                    mock.fails = 0
                    mock.session = {"id": binascii.hexlify(os.urandom(8)).decode(),
                                    "csrf": binascii.hexlify(os.urandom(8)).decode(),
                                    "key": aes_key}
                    payload = {"result": "ZCFG_SUCCESS", "sessionkey": mock.session["csrf"],
                               "loginAccount": "admin", "loginLevel": "high"}
                    return self._send(200, mock._enc(json.dumps(payload), aes_key),
                                      {"Set-Cookie": "Session=%s; Path=/; HttpOnly" % mock.session["id"]})

            def _authed(self, method, path, body):
                with mock.lock:
                    cookie = self.headers.get("Cookie") or ""
                    if not mock.session or ("Session=" + mock.session["id"]) not in cookie:
                        return self._send(401, {"result": "Invalid Username or Password"})
                    key = mock.session["key"]
                    if method in ("POST", "PUT", "DELETE"):
                        if self.headers.get("CSRFToken") != mock.session["csrf"]:
                            return self._send(403, {"result": "ZCFG_INVALID_CSRF"})
                    query = urllib.parse.parse_qs(self.path.split("?")[1] if "?" in self.path else "")
                    oid = (query.get("oid") or [""])[0]
                    index = (query.get("Index") or [None])[0]
                    payload = None
                    if body:
                        try:
                            payload = json.loads(mock._dec(body, key))
                        except Exception:
                            payload = json.loads(body)
                    result = mock._dal(method, oid, index, payload)
                    # key rotation on every write, like the real firmware
                    if method in ("POST", "PUT", "DELETE"):
                        mock.session["csrf"] = binascii.hexlify(os.urandom(8)).decode()
                        if isinstance(result, dict):
                            result = dict(result)
                            result["sessionkey"] = mock.session["csrf"]
                    mock.requests.append((method, path, oid, index))
                    return self._send(200, mock._enc(json.dumps(result), key))

        return Handler

    def _dal(self, method, oid, index, payload):
        if oid == "lanhosts":
            return {"result": "ZCFG_SUCCESS",
                    "Object": [{"wanInfo": {"wanStatus": 1}, "lanhosts": self.hosts}]}
        if oid == "qos_general":
            return {"result": "ZCFG_SUCCESS", "Object": [{"Enable": True, "UpRate": 0, "DownRate": 0}]}
        if oid in ("qos_queue", "qos_class", "qos_policer", "paren_ctl"):
            store = {"qos_queue": self.queues, "qos_class": self.classes,
                     "qos_policer": self.policers, "paren_ctl": self.parental}[oid]
            if method == "GET":
                return {"result": "ZCFG_SUCCESS", "Object": store}
            if oid == "paren_ctl" and method == "PUT" and payload and \
                    "PrentalCtlEnable" in payload and "pcpName" not in payload:
                self.parental[0]["PrentalCtlEnable"] = str(payload["PrentalCtlEnable"]) in ("1", "True", "true")
                return {"result": "ZCFG_SUCCESS"}
            if method == "POST":
                new = dict(payload or {})
                if oid == "paren_ctl" and len(self.parental) >= self.parental[0].get("MaxLenPrentalCtlPrf", 12) + 1:
                    return {"result": "ZCFG_INVALID_PARAM_VALUE"}
                used = [int(o.get("Index", 0)) for o in store]
                new["Index"] = max(used) + 1 if used else 1
                store.append(new)
                return {"result": "ZCFG_SUCCESS", "Object": [new]}
            if method == "PUT":
                idx = int(index if index is not None else (payload or {}).get("Index", 0))
                for pos, obj in enumerate(store):
                    if int(obj.get("Index", -1)) == idx:
                        store[pos] = dict(payload or {})
                        return {"result": "ZCFG_SUCCESS"}
                return {"result": "ZCFG_NO_SUCH_OBJECT"}
            if method == "DELETE":
                idx = int(index if index is not None else -1)
                for pos, obj in enumerate(store):
                    if int(obj.get("Index", -1)) == idx:
                        store.pop(pos)
                        return {"result": "ZCFG_SUCCESS"}
                return {"result": "ZCFG_NO_SUCH_OBJECT"}
        if oid == "":
            return {"result": "ZCFG_NO_SUCH_OBJECT"}
        return {"result": "ZCFG_NO_SUCH_OBJECT"}


# ----------------------------------------------------------------------------
# Web UI: Arabic, right-to-left, big buttons, served on 127.0.0.1
# ----------------------------------------------------------------------------

import html as _html


def esc(text):
    return _html.escape(str(text if text is not None else ""))


CSS = """
:root { color-scheme: light; }
* { box-sizing: border-box; -webkit-tap-highlight-color: rgba(0,0,0,0.06); }
body {
  margin: 0; padding: 0 0 90px 0; background: #f2f4f7; color: #16202c;
  font-family: "Noto Naskh Arabic", "Droid Arabic Naskh", "Cairo", system-ui, sans-serif, "Noto Color Emoji", "Apple Color Emoji";
  font-size: 18px; line-height: 1.7; direction: rtl;
}
header {
  position: sticky; top: 0; z-index: 10; background: #0b6b4f; color: #fff;
  padding: 14px 16px; font-size: 21px; font-weight: 700; display: flex;
  align-items: center; justify-content: space-between; gap: 10px;
}
header .sub { font-size: 13px; font-weight: 400; opacity: .85; }
main { padding: 14px; max-width: 720px; margin: 0 auto; }
.card {
  background: #fff; border-radius: 18px; padding: 16px; margin: 0 0 14px 0;
  box-shadow: 0 1px 3px rgba(16,32,48,.10); border: 1px solid #e3e8ef;
}
.card h2 { margin: 0 0 10px 0; font-size: 20px; }
.row { display: flex; align-items: center; justify-content: space-between; gap: 12px; }
.muted { color: #64748b; font-size: 15px; }
.big { font-size: 26px; font-weight: 700; }
.btn {
  display: block; width: 100%; text-align: center; padding: 16px; margin: 10px 0 0 0;
  border-radius: 16px; border: 0; background: #0b6b4f; color: #fff; font-size: 19px;
  font-weight: 700; text-decoration: none; cursor: pointer; min-height: 58px;
}
.btn.alt { background: #e8eef7; color: #16202c; }
.btn.red { background: #b42318; }
.btn.gray { background: #475467; }
.btn.small { padding: 12px; font-size: 17px; min-height: 48px; }
input, select {
  width: 100%; padding: 14px; font-size: 19px; border-radius: 14px;
  border: 1.5px solid #c9d3e0; background: #fbfcfe; margin: 6px 0 4px 0;
  font-family: inherit; direction: rtl;
}
input[type=number] { direction: ltr; text-align: center; }
label { font-size: 16px; color: #334155; display: block; margin-top: 8px; }
.dev { display: flex; align-items: center; gap: 12px; }
.dev .icon { font-size: 30px; width: 42px; text-align: center; }
.dev .meta { flex: 1; min-width: 0; }
.dev .name { font-weight: 700; font-size: 19px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.dev .info { color: #64748b; font-size: 14px; }
.pill { display: inline-block; padding: 2px 10px; border-radius: 999px; font-size: 13px; background: #eef2f7; color: #334155; }
.pill.on { background: #d9f2e6; color: #0b6b4f; }
.pill.off { background: #fde8e6; color: #b42318; }
.bar { height: 12px; background: #e8edf3; border-radius: 999px; overflow: hidden; margin: 8px 0; }
.bar span { display: block; height: 100%; background: #0b6b4f; }
.bar span.warn { background: #d97706; }
.bar span.full { background: #b42318; }
nav {
  position: fixed; bottom: 0; right: 0; left: 0; background: #fff; border-top: 1px solid #e3e8ef;
  display: flex; justify-content: space-around; padding: 8px 4px calc(8px + env(safe-area-inset-bottom));
}
nav a {
  flex: 1; text-align: center; text-decoration: none; color: #475467; font-size: 14px;
  padding: 8px 2px; border-radius: 12px;
}
nav a.active { color: #0b6b4f; font-weight: 700; background: #e9f5f0; }
nav a .ico { display: block; font-size: 22px; }
.flash { padding: 14px 16px; border-radius: 14px; margin-bottom: 14px; font-weight: 700; }
.flash.ok { background: #d9f2e6; color: #0b6b4f; }
.flash.err { background: #fde8e6; color: #b42318; }
.flash.info { background: #e8eef7; color: #1d3b6b; }
details { margin-top: 10px; }
details pre {
  background: #0f172a; color: #e2e8f0; padding: 12px; border-radius: 12px;
  font-size: 12px; direction: ltr; text-align: left; overflow-x: auto; white-space: pre-wrap;
  word-break: break-all;
}
summary { cursor: pointer; color: #0b6b4f; font-size: 16px; }
.two { display: flex; gap: 10px; }
.two > div { flex: 1; }
.hint { font-size: 14px; color: #64748b; margin-top: 6px; }
.spin { width: 40px; height: 40px; border: 4px solid #dfe7ef; border-top-color: #0b6b4f;
  border-radius: 50%; margin: 10px auto; animation: sp .9s linear infinite; }
@keyframes sp { to { transform: rotate(360deg); } }
"""

NAV = [
    ("/", "🏠", "الأجهزة"),
    ("/diag", "🩺", "التشخيص"),
    ("/help", "❓", "مساعدة"),
    ("/settings", "⚙️", "الإعدادات"),
]


def page(title, body, active="/", flash=None, refresh=None, sub=""):
    nav_html = "".join(
        '<a href="%s" class="%s"><span class="ico">%s</span>%s</a>' % (
            url, "active" if url == active else "", icon, label)
        for url, icon, label in NAV)
    flash_html = ""
    if flash:
        kind, text = flash
        flash_html = '<div class="flash %s">%s</div>' % (kind, esc(text))
    meta = '<meta http-equiv="refresh" content="%d">' % refresh if refresh else ""
    return """<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>%s</title>
%s
<style>%s</style>
</head>
<body>
<header><div>%s<div class="sub">%s</div></div><div style="font-size:24px">📶</div></header>
<main>
%s
%s
</main>
<nav>%s</nav>
</body>
</html>""" % (esc(title), meta, CSS, esc(title), esc(sub), flash_html, body, nav_html)


class AppState(object):
    """Everything the web handlers need."""

    def __init__(self, client, store, controller, diag, mock=None):
        self.client = client
        self.store = store
        self.controller = controller
        self.diag = diag
        self.mock = mock
        self.last_error = None
        self.connected = False
        self.router_info = {}
        self.devices = []
        self.last_poll = 0
        self.last_attempt = 0.0
        self.poll_note = ""
        self.lock = threading.RLock()

    def refresh(self, force=False, blocking=True):
        """Talk to the router. Never called before a page has been sent to the browser."""
        if not force and self.last_error is not None and (time.time() - self.last_attempt) < 15:
            return self.devices
        if blocking:
            self.lock.acquire()
        elif not self.lock.acquire(False):
            return self.devices
        try:
            self.last_attempt = time.time()
            try:
                self.client.login()
                self.connected = True
                self.devices = self.controller.devices()
                self.controller.enforce_caps(self.devices)
                self.last_poll = time.time()
                self.last_error = None
                self.router_info = self.client.router_info
                return self.devices
            except RouterError as exc:
                self.connected = False
                self.last_error = exc
                return []
            except Exception as exc:  # never leak a stack trace to him
                self.connected = False
                self.last_error = RouterError(
                    "حصلت مشكلة غير متوقعة وأنا بجيب بيانات الراوتر.", "%r" % exc)
                return []
        finally:
            try:
                self.lock.release()
            except RuntimeError:
                pass


# ----------------------------------------------------------------------------
# HTML building blocks
# ----------------------------------------------------------------------------

def device_card(dev, st, store):
    gb = store.usage_gb(dev.mac)
    total = st.get("total_rx", 0) + st.get("total_tx", 0)
    limit = float(st.get("limit_gb") or 0)
    tags = []
    if st.get("limit_down_mbps") or st.get("limit_up_mbps"):
        tags.append("سرعة محدودة")
    if st.get("priority"):
        tags.append("أولوية ألعاب")

    router_seen = (dev.rx or 0) + (dev.tx or 0)
    if limit:
        pct = min(100, int(gb / limit * 100)) if limit else 0
        cls = "full" if pct >= 100 else ("warn" if pct >= 80 else "")
        bar = '<div class="bar"><span class="%s" style="width:%d%%"></span></div>' % (cls, pct)
        usage_line = '<div class="muted">التطبيق حسب: %s جيجا من %s جيجا</div>' % (
            ("%.2f" % gb), ("%g" % limit))
    else:
        bar = ""
        usage_line = '<div class="muted">استهلاك الراوتر: %s</div>' % esc(human_bytes(router_seen))
    pills = ""
    if st.get("blocked_by_app"):
        pills += '<span class="pill off">محجوب</span> '
    elif dev.active:
        pills += '<span class="pill on">متوصل</span> '
    else:
        pills += '<span class="pill off">مش متوصل</span> '
    if tags:
        pills += '<span class="pill">%s</span>' % esc(" · ".join(tags))
    return """
<div class="card">
  <a href="/dev?mac=%s" style="text-decoration:none;color:inherit">
  <div class="dev">
    <div class="icon">%s</div>
    <div class="meta">
      <div class="name">%s</div>
      <div class="info">%s · %s</div>
    </div>
    <div style="font-size:22px;color:#94a3b8">‹</div>
  </div>
  %s
  %s
  <div style="margin-top:8px">%s</div>
  </a>
</div>""" % (esc(dev.mac), dev.icon, esc(dev.name), esc(dev.kind_label),
             esc(dev.ip or "بدون عنوان"), bar, usage_line, pills)


def error_card(exc):
    return """
<div class="card">
  <h2>مش قادر أوصل للراوتر</h2>
  <div class="flash err">%s</div>
  <div class="muted">اتأكد إن الموبايل على واي فاي البيت، وإن الراوتر شغال، وبعدين جرّب تاني.</div>
  <button class="btn" onclick="load(true)">حاول تاني</button>
  <a class="btn alt" href="/diag">افتح التشخيص وصوّر الشاشة</a>
  <details><summary>التفاصيل التقنية</summary><pre>%s</pre></details>
</div>""" % (esc(getattr(exc, "ar", str(exc))), esc(getattr(exc, "detail", "")))


def render_home_fragment(app):
    parts = []
    if app.last_error is not None:
        parts.append(error_card(app.last_error))
    devices = sorted(app.devices, key=lambda d: (not d.active, -(d.rx + d.tx)))
    if devices:
        cards = "".join(device_card(d, app.store.device_state(d.mac), app.store) for d in devices)
        online = len([d for d in devices if d.active])
        now = time.strftime("%I:%M %p").replace("AM", "ص").replace("PM", "م")
        parts.append("""<div class="card">
        <div class="row"><div class="big">%d جهاز متوصل</div><div class="muted">%s</div></div>
        <div class="hint">دوس على أي جهاز تحدد سرعته أو تعمل له أولوية أو تحدد له جيجا.</div>
        </div>""" % (online, esc(now)))
        parts.append(cards)
    elif app.last_error is None:
        parts.append("""<div class="card"><h2>مفيش أجهزة ظاهرة</h2>
        <p class="muted">التطبيق متوصل بالراوتر بس مش شايف أجهزة. جرّب تحديث الصفحة، ولو فضلت فاضية افتح شاشة التشخيص وشوف الرد.</p>
        <button class="btn" onclick="load(true)">تحديث</button></div>""")
    parts.append("""<div class="card">
    <h2>ملاحظات مهمة</h2>
    <div class="muted">• أولوية الألعاب بتأثر على الرفع (اللي الموبايل بيبعته)، مش على التحميل.<br>
    • عدّاد الجيجا بيحسب طول ما التطبيق شغال بس. لو قفلت التطبيق أو الراوتر اتفصل، الفترة دي مش محسوبة.<br>
    • لو الراوتر عمل ريستارت، التطبيق بيفهم إن العدادات رجعت من الأول ومش بيحسبها مرتين.</div>
    </div>""")
    return "".join(parts)


SHELL_JS = """
<script>
var FRAG = "__FRAG__";
var REFRESH = __REFRESH__;
var LOADING = "__LOADING__";
var WAIT_MS = __WAIT__;
var box = document.getElementById("content");
var loader = document.getElementById("loader");
var ctl = null, timer = null, tick = null, aborted = false;
function arNum(n) {
  var d = "٠١٢٣٤٥٦٧٨٩";
  return String(n).split("").map(function (c) { return d[+c] || c; }).join("");
}
function setLoading(on, text) {
  if (on) {
    loader.querySelector(".txt").textContent = text || LOADING;
    loader.style.display = "";
  } else {
    loader.style.display = "none";
  }
}
function stopTimers() {
  if (timer) { clearTimeout(timer); timer = null; }
  if (tick) { clearInterval(tick); tick = null; }
}
function show(html) { stopTimers(); setLoading(false); box.innerHTML = html; }
function fail() {
  stopTimers(); setLoading(false);
  box.innerHTML = '<div class="card"><h2>الراوتر مش بيرد</h2>' +
    '<div class="flash err">مش قادر أوصل للراوتر دلوقتي. اتأكد إنك على واي فاي البيت وإن الراوتر شغال.</div>' +
    '<button class="btn" onclick="load(true)">حاول تاني</button>' +
    '<a class="btn alt" href="/settings">غيّر وقت الانتظار</a>' +
    '<a class="btn alt" href="/diag">افتح التشخيص وصوّر الشاشة</a></div>';
}
function cancelled() {
  stopTimers(); setLoading(false);
  box.innerHTML = '<div class="card"><h2>وقفت المحاولة</h2>' +
    '<div class="muted">لو الراوتر بطيء، جرّب تاني، أو زوّد وقت الانتظار من الإعدادات.</div>' +
    '<button class="btn" onclick="load(true)">حاول تاني</button>' +
    '<a class="btn alt" href="/settings">الإعدادات</a></div>';
}
function load(force, silent) {
  if (ctl) { aborted = true; try { ctl.abort(); } catch (e) {} }
  stopTimers();
  aborted = false;
  if (!silent) { setLoading(true); }
  var started = Date.now();
  tick = setInterval(function () {
    if (loader.style.display !== "none") {
      var secs = Math.round((Date.now() - started) / 1000);
      loader.querySelector(".txt").textContent = "بيحاول… " + arNum(secs) + " ثانية";
    }
  }, 1000);
  var url = FRAG + (force ? ((FRAG.indexOf("?") >= 0 ? "&" : "?") + "force=1") : "");
  ctl = new AbortController();
  timer = setTimeout(function () { aborted = true; try { ctl.abort(); } catch (e) {} }, WAIT_MS);
  fetch(url, { signal: ctl.signal, cache: "no-store" })
    .then(function (r) { return r.text(); })
    .then(function (h) { if (!aborted) { show(h); } })
    .catch(function () { if (!aborted) { fail(); } });
}
function cancelLoad() {
  aborted = true;
  if (ctl) { try { ctl.abort(); } catch (e) {} }
  cancelled();
}
load(false, false);
if (REFRESH > 0) { setInterval(function () { load(false, true); }, REFRESH * 1000); }
</script>
"""


def render_shell(title, active, sub, frag_url, loading="بجيب الأجهزة…", refresh_seconds=0, wait_ms=95000):
    nav_html = "".join(
        '<a href="%s" class="%s"><span class="ico">%s</span>%s</a>' % (
            url, "active" if url == active else "", icon, label)
        for url, icon, label in NAV)
    script = (SHELL_JS.replace("__FRAG__", frag_url)
              .replace("__REFRESH__", str(int(refresh_seconds)))
              .replace("__WAIT__", str(int(wait_ms)))
              .replace("__LOADING__", loading))
    return """<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>%s</title>
<style>%s</style>
</head>
<body>
<header><div>%s<div class="sub">%s</div></div><div style="font-size:24px">📶</div></header>
<main>
  <div id="loader" class="card" style="text-align:center">
    <div class="spin"></div>
    <div class="txt muted">%s</div>
    <button class="btn alt small" onclick="cancelLoad()">إلغاء المحاولة</button>
  </div>
  <div id="content"></div>
  <noscript><div class="card"><a class="btn" href="%s">اضغط هنا لو الصفحة واقفة</a></div></noscript>
</main>
<nav>%s</nav>
%s
</body>
</html>""" % (esc(title), CSS, esc(title), esc(sub), esc(loading), esc(frag_url), nav_html, script)


def _sub_title(app):
    if not app.connected:
        return "مش متوصل بالراوتر"
    online = len([d for d in app.devices if d.active])
    return "متوصل · %d جهاز على الشبكة" % online


def render_device_fragment(app, mac, flash=None):
    mac = mac_norm(mac)
    dev = None
    for item in app.devices:
        if item.mac == mac:
            dev = item
            break
    st = app.store.device_state(mac)
    if dev is None:
        dev = A_dummy_device(mac, st)
    gb = app.store.usage_gb(mac)
    total = st.get("total_rx", 0) + st.get("total_tx", 0)
    limit = float(st.get("limit_gb") or 0)
    pct = min(100, int(gb / limit * 100)) if limit else 0
    bar_cls = "full" if pct >= 100 else ("warn" if pct >= 80 else "")
    cap_line = ("%s جيجا من %s جيجا" % (("%.2f" % gb), ("%g" % limit))) if limit else ("%s مستخدم" % human_bytes(total))
    down = st.get("limit_down_mbps") or 0
    up = st.get("limit_up_mbps") or 0
    prio = bool(st.get("priority"))
    blocked = bool(st.get("blocked_by_app"))
    body = """
<div class="card">
  <div class="dev">
    <div class="icon">%s</div>
    <div class="meta"><div class="name">%s</div>
    <div class="info">%s · %s</div></div>
  </div>
  <div class="row" style="margin-top:10px">
    <div class="muted">العنوان</div><div>%s</div>
  </div>
  <div class="row"><div class="muted">المعرّف</div><div style="direction:ltr;font-size:14px">%s</div></div>
  <div class="row"><div class="muted">الاتصال</div><div>%s</div></div>
  <div class="row"><div class="muted">نزّل (من الراوتر)</div><div>%s</div></div>
  <div class="row"><div class="muted">رفع (من الراوتر)</div><div>%s</div></div>
  <div class="row"><div class="muted">إجمالي من الراوتر</div><div>%s</div></div>
</div>

<div class="card">
  <h2>الاستخدام</h2>
  <div class="bar"><span class="%s" style="width:%d%%"></span></div>
  <div class="big">%s</div>
  <div class="hint">عدّاد التطبيق بيبدأ من استهلاك الراوتر وقت ما تظبط الحد، وبعد كده بيحسب بنفسه. الأرقام اللي فوق جاية من الراوتر من أول ما الجهاز اتوصل.</div>
  <a class="btn alt" href="/dev?mac=%s">تحديث</a>
</div>

<div class="card">
  <h2>حد السرعة</h2>
  <form method="post" action="/dev/speed">
    <input type="hidden" name="mac" value="%s">
    <div class="two">
      <div><label>التحميل (ميجا)</label><input type="number" name="down" min="0" max="200" step="1" value="%s" inputmode="numeric"></div>
      <div><label>الرفع (ميجا)</label><input type="number" name="up" min="0" max="200" step="1" value="%s" inputmode="numeric"></div>
    </div>
    <div class="hint">اكتب 0 يعني بدون حد. الرقم بالميجا بت في الثانية.</div>
    <button class="btn" type="submit">حفظ الحد</button>
  </form>
</div>

<div class="card">
  <h2>أولوية الألعاب</h2>
  <div class="muted">%s</div>
  <form method="post" action="/dev/priority">
    <input type="hidden" name="mac" value="%s">
    <input type="hidden" name="on" value="%s">
    <button class="btn %s" type="submit">%s</button>
  </form>
</div>

<div class="card">
  <h2>حد الجيجا</h2>
  <div class="muted">لما الجهاز يخلص الحد، التطبيق بيحجبه من النت لحد ما تعمل تصفير.</div>
  <form method="post" action="/dev/cap">
    <input type="hidden" name="mac" value="%s">
    <label>الحد بالجيجا</label>
    <input type="number" name="gb" min="0" max="2000" step="0.5" value="%s" inputmode="decimal">
    <div class="hint">0 يعني بدون حد.</div>
    <button class="btn" type="submit">حفظ الحد</button>
  </form>
</div>

<div class="card">
  <h2>الحجب</h2>
  <div class="muted">%s</div>
  <form method="post" action="/dev/block">
    <input type="hidden" name="mac" value="%s">
    <input type="hidden" name="action" value="%s">
    <button class="btn %s" type="submit">%s</button>
  </form>
  <form method="post" action="/dev/reset">
    <input type="hidden" name="mac" value="%s">
    <button class="btn alt" type="submit">تصفير العدّاد وفك الحجب</button>
  </form>
</div>
""" % (dev.icon, esc(dev.name), esc(dev.kind_label), esc(dev.ip or "بدون عنوان"),
       esc(dev.ip or "-"), esc(dev.mac), esc(dev.conn_type or "-"),
       human_bytes(dev.rx), human_bytes(dev.tx), human_bytes((dev.rx or 0) + (dev.tx or 0)),
       bar_cls, pct, cap_line, esc(mac),
       esc(mac), esc(int(down)), esc(int(up)),
       "الجهاز ده دلوقتي في أعلى أولوية، يعني النت بتاعه بيتقدّم على باقي الأجهزة في الرفع." if prio
       else "شغّلها لو بتلعب أونلاين وعايز النت بتاعك ميتهزش.",
       esc(mac), "0" if prio else "1",
       "alt" if prio else "", "إلغاء أولوية الألعاب" if prio else "تشغيل أولوية الألعاب",
       esc(mac), ("%g" % limit) if limit else "0",
       "الجهاز محجوب دلوقتي عن النت." if blocked else "لو عايز تقطع النت عن الجهاز ده مؤقتاً.",
       esc(mac), "unblock" if blocked else "block",
       "alt" if blocked else "red", "فك الحجب" if blocked else "احجب الجهاز",
       esc(mac))
    if flash:
        body = '<div class="flash %s">%s</div>' % (esc(flash[0]), esc(flash[1])) + body
    return body


def A_dummy_device(mac, st):
    dev = Device(mac=mac, name=st.get("name") or ("جهاز " + mac[-5:]), ip=st.get("ip") or "",
                 hostname="", vendor_class="", conn_type="", active=False, rx=0, tx=0)
    return dev


CONNECT_JS = """
<script>
var WAIT = __WAIT__;
var box = document.getElementById("testbox");
var ctl = null, tick = null, timer = null;
function arNum(n) {
  var d = "٠١٢٣٤٥٦٧٨٩";
  return String(n).split("").map(function (c) { return d[+c] || c; }).join("");
}
function start() {
  box.innerHTML = '<div class="card" style="text-align:center"><div class="spin"></div>' +
    '<div class="txt muted" id="ttext">بيحاول… ٠ ثانية</div>' +
    '<button class="btn alt small" onclick="stopit()">إلغاء المحاولة</button></div>';
  var started = Date.now();
  tick = setInterval(function () {
    var el = document.getElementById("ttext");
    if (el) { el.textContent = "بيحاول… " + arNum(Math.round((Date.now() - started) / 1000)) + " ثانية"; }
  }, 1000);
  ctl = new AbortController();
  timer = setTimeout(function () { try { ctl.abort(); } catch (e) {} }, WAIT);
  fetch("/frag/connect", { signal: ctl.signal, cache: "no-store" })
    .then(function (r) { return r.text(); })
    .then(function (h) { clearInterval(tick); clearTimeout(timer); box.innerHTML = h; })
    .catch(function () {
      clearInterval(tick); clearTimeout(timer);
      box.innerHTML = '<div class="card"><h2>وقفت المحاولة</h2>' +
        '<button class="btn" onclick="start()">حاول تاني</button></div>';
    });
}
function stopit() {
  if (ctl) { try { ctl.abort(); } catch (e) {} }
  clearInterval(tick); clearTimeout(timer);
  box.innerHTML = '<div class="card"><h2>وقفت المحاولة</h2>' +
    '<div class="muted">لو الراوتر بطيء، زوّد وقت الانتظار وجرّب تاني.</div>' +
    '<button class="btn" onclick="start()">حاول تاني</button></div>';
}
start();
</script>
"""


def _host_hint(current):
    net = detect_network()
    if net.get("gateway") and current and net["gateway"] != current:
        return "الجيت واي اللي الموبايل شايفه: %s" % net["gateway"]
    if net.get("gateway"):
        return "الجيت واي اللي الموبايل شايفه: %s (اتحط لوحده)" % net["gateway"]
    if net.get("ip"):
        return "عنوان الموبايل: %s. لو الراوتر مش بيرد، جرّب .1 بتاع نفس الشبكة." % net["ip"]
    return "العنوان الغالب 192.168.1.1، وتقدر تغيّره لو تعرف عنوان تاني."


def render_settings(app, flash=None, test=False, wait_ms=95000):
    s = app.store.settings
    try:
        timeout_value = int(s.get("timeout") or 30)
    except Exception:
        timeout_value = 30
    measured = getattr(app.client, "last_login_seconds", None)
    if measured is None:
        measured_line = "لسه مجربناش نوصل"
    elif measured < 1:
        measured_line = "الراوتر رد في أقل من ثانية"
    else:
        measured_line = "الراوتر رد في %g ثانية" % measured
    if app.last_error is not None:
        state_line = "مش متوصل ❌"
    elif app.connected:
        state_line = "متوصل ✅"
    else:
        state_line = "لسه"
    body = """
<div class="card">
  <h2>بيانات الراوتر</h2>
  <div class="muted">العنوان الغالب هو 192.168.1.1 وكلمة السر مكتوبة على الاستيكر اللي تحت الراوتر.</div>
  <form method="post" action="/settings">
    <label>عنوان الراوتر</label>
    <input name="host" value="%s" inputmode="url" dir="ltr">
    <div class="hint">%s</div>
    <label>كلمة سر الراوتر</label>
    <input name="password" type="password" value="%s" dir="ltr">
    <label>وقت الانتظار (ثانية)</label>
    <input name="timeout" type="number" min="5" max="120" step="5" value="%d" inputmode="numeric">
    <div class="hint">لو الراوتر بطيء زوّد الرقم. من 5 لـ 120 ثانية، والافتراضي 30.</div>
    <label><input type="checkbox" name="remember" value="1" %s style="width:22px;height:22px;vertical-align:middle"> احفظ كلمة السر على الموبايل</label>
    <button class="btn" type="submit">حفظ وتجربة الاتصال</button>
  </form>
</div>
%s
<div class="card">
  <h2>حالة الاتصال</h2>
  <div class="row"><div class="muted">الراوتر</div><div>%s</div></div>
  <div class="row"><div class="muted">آخر رد</div><div>%s</div></div>
  <div class="row"><div class="muted">الموديل</div><div>%s</div></div>
  <div class="row"><div class="muted">الفيرموير</div><div style="direction:ltr;font-size:14px">%s</div></div>
  <div class="row"><div class="muted">آخر تحديث</div><div>%s</div></div>
  <a class="btn alt" href="/settings">تحديث الحالة</a>
</div>
""" % (esc(s.get("host", "")), esc(_host_hint(s.get("host"))),
       esc(s.get("password", "")), timeout_value,
       "checked" if s.get("remember") else "",
       '<div id="testbox"></div>' if test else "",
       state_line, esc(measured_line),
       esc((app.router_info or {}).get("model", "-")),
       esc((app.router_info or {}).get("firmware", "-")),
       esc(time.strftime("%I:%M:%S").replace("AM", "ص").replace("PM", "م") if app.last_poll else "-"))
    if test:
        body += CONNECT_JS.replace("__WAIT__", str(int(wait_ms)))
    return page("الإعدادات", body, "/settings", flash=flash, sub="بيانات الدخول")


def render_network_card(net, scan=None):
    rows = []
    for host in net.get("candidates", [])[:8]:
        state = "لسه"
        if scan and host in scan:
            info = scan[host]
            if info.get("443"):
                state = "مفتوح 443"
            elif info.get("80"):
                state = "مفتوح 80"
            else:
                state = "مقفول"
        rows.append('<div class="row"><div style="direction:ltr;font-size:14px">%s</div><div>%s</div></div>' % (esc(host), esc(state)))
    return """
<div class="card">
  <h2>شبكة الموبايل</h2>
  <div class="row"><div class="muted">عنوان الموبايل</div><div style="direction:ltr">%s</div></div>
  <div class="row"><div class="muted">الجيت واي من الموبايل</div><div style="direction:ltr">%s</div></div>
  <div class="row"><div class="muted">مصدر العنوان</div><div>%s</div></div>
  <div class="muted" style="margin-top:8px">العناوين اللي بنجربها:</div>
  %s
  <button class="btn alt small" onclick="scanNow()">افحص الشبكة</button>
</div>""" % (esc(net.get("ip") or "-"), esc(net.get("gateway") or "-"),
             esc("من /proc/net/route" if net.get("gateway") else "مش مقروء، بنجرب العناوين المعتادة"),
             "".join(rows) or '<div class="muted">-</div>')


SCAN_JS = """
<script>
function scanNow() {
  var card = document.getElementById("netcard");
  card.innerHTML = '<div class="card" style="text-align:center"><div class="spin"></div>' +
    '<div class="muted">بفحص العناوين…</div></div>';
  fetch("/frag/scan", { cache: "no-store" })
    .then(function (r) { return r.text(); })
    .then(function (h) { card.innerHTML = h; })
    .catch(function () { card.innerHTML = '<div class="card"><div class="flash err">الفحص مشتغلش</div></div>'; });
}
</script>
"""


def render_diag(app, flash=None):
    items = app.diag.snapshot()
    caps = app.controller.caps.as_dict() if app.controller.caps.checked else {}
    rows = []
    for item in items[:60]:
        rows.append("""
<div class="card">
  <div class="row"><div><b style="direction:ltr;display:inline-block">%s %s</b></div>
  <div class="pill %s">%s</div></div>
  <div class="muted">%s · %s</div>
  <details><summary>الرد الخام</summary><pre>%s</pre></details>
  <details><summary>الطلب الخام</summary><pre>%s</pre></details>
</div>""" % (esc(item["method"]), esc(item["url"]), "on" if item["ok"] else "off",
             esc(item["status"]), esc(item["time"]), esc(item["note"]),
             esc(item["response"] or "-"), esc(item["request"] or "-")))
    oid_rows = "".join(
        '<div class="row"><div style="direction:ltr;font-size:14px">%s</div><div>%s</div></div>' % (
            esc(oid), "موجود (%s)" % esc(info.get("count")) if info.get("exists") else "مش موجود")
        for oid, info in (caps.get("oids") or {}).items())
    net = detect_network()
    body = """
<div id="netcard">%s</div>
<div class="card">
  <h2>قدرات الراوتر</h2>
  <div class="muted">دي الحاجات اللي التطبيق بيسأل عليها الراوتر عشان يعرف يعمل إيه.</div>
  %s
  <details><summary>أسماء الخانات اللي التطبيق لاقاها</summary><pre>%s</pre></details>
</div>
<div class="card">
  <h2>آخر الطلبات</h2>
  <div class="muted">لو حاجة مش شغالة، صوّر الشاشة دي وابعتها.</div>
  <form method="post" action="/diag/clear"><button class="btn alt" type="submit">تنضيف السجل</button></form>
</div>
%s
""" % (render_network_card(net), oid_rows or '<div class="muted">لسه متسألناش</div>',
       esc(json.dumps(caps.get("qos_fields") or {}, ensure_ascii=False, indent=1)),
       "".join(rows) or '<div class="card muted">مفيش طلبات لسه</div>')
    body += SCAN_JS
    return page("التشخيص", body, "/diag", flash=flash, sub="للمساعدة في التصوير")


def render_help(app):
    body = """
<div class="card">
  <h2>إزاي تستخدم التطبيق</h2>
  <div class="muted">
  1. افتح تطبيق Termux وسيبه مفتوح.<br>
  2. افتح المتصفح واكتب العنوان اللي ظهر في Termux.<br>
  3. من الشاشة الرئيسية دوس على أي جهاز عشان تحدد سرعته أو أولويته أو حده.<br>
  </div>
</div>
<div class="card">
  <h2>عشان التطبيق يفضل شغال</h2>
  <div class="muted">
  • من إشعار Termux اللي فوق، دوس «Acquire wakelock».<br>
  • في إعدادات الموبايل، خلي Termux مستثنى من توفير البطارية.<br>
  • سيب الموبايل على الشاحن ووصل بالواي فاي.<br>
  • لو الموبايل قفل الشاشة، التطبيق بيكمل شغل عادي.
  </div>
</div>
<div class="card">
  <h2>لو الراوتر مش بيرد</h2>
  <div class="muted">
  • اتأكد إنك على واي فاي البيت مش بيانات الموبايل.<br>
  • افتح المتصفح وجرب 192.168.1.1.<br>
  • لو الصفحة دي مش بتفتح، الراوتر نفسه محتاج ريستارت.
  </div>
</div>
<div class="card">
  <h2>الحدود الحقيقية</h2>
  <div class="muted">
  • حد السرعة اللي التطبيق بيقدر يعمله على الراوتر ده بيأثر على الرفع، والتحميل حسب ما الفيرموير بيسمح.<br>
  • الراوتر مش بيحتفظ بتاريخ الجيجا، فالتطبيق هو اللي بيحسبها بنفسه طول ما هو شغال.
  </div>
</div>"""
    return page("مساعدة", body, "/help", sub="خطوة بخطوة")


def render_error(app, exc, back="/"):
    body = """
<div class="card">
  <h2>حصلت مشكلة</h2>
  <div class="flash err">%s</div>
  <a class="btn" href="%s">حاول تاني</a>
  <a class="btn alt" href="/diag">افتح التشخيص</a>
  <details><summary>التفاصيل التقنية</summary><pre>%s</pre></details>
</div>""" % (esc(getattr(exc, "ar", str(exc))), esc(back), esc(getattr(exc, "detail", "")))
    return page("مشكلة", body, "/", sub="اتأكد من الاتصال")


# ----------------------------------------------------------------------------
# HTTP server: routes, background poller, startup
# ----------------------------------------------------------------------------

import http.server as _http_server


def fmt_mbps(value):
    try:
        value = float(value or 0)
    except Exception:
        return 0
    return int(value) if value == int(value) else value


def _wait_ms(app, extra=20):
    """How long the browser waits before giving up, always longer than the router timeout."""
    try:
        timeout = int(app.store.settings.get("timeout") or 30)
    except Exception:
        timeout = 30
    return max(45, timeout * 3 + extra) * 1000


def connect_test(app):
    """Find the router: scan the addresses the phone can see, then log in to the one that answers."""
    settings = app.store.settings
    configured = (settings.get("host") or "").strip()
    fixed_port = int(settings.get("port") or 0)
    try:
        app.client.timeout = max(5, min(120, int(settings.get("timeout") or 30)))
    except Exception:
        app.client.timeout = 30

    net = detect_network()
    if fixed_port:
        order = [configured or "127.0.0.1"]
        scan = {}
    else:
        order = []
        for host in [configured, net.get("gateway")] + list(net.get("candidates") or []):
            if host and host not in order:
                order.append(host)
        order = order[:8]
        scan = scan_hosts(order)

    tried = []
    first_error = None
    for host in order:
        if fixed_port:
            scheme = settings.get("scheme") or "http"
        else:
            ports = scan.get(host) or {}
            if ports.get("443"):
                scheme = "https"
            elif ports.get("80"):
                scheme = "http"
            else:
                tried.append((host, "مقفول"))
                continue
        app.client.host = host
        app.client.scheme = scheme
        app.client.port = fixed_port or None
        app.client.logged_in = False
        app.client.cookie = None
        app.client.csrf = None
        try:
            app.client.login(force=True, probe=5)
        except RouterError as exc:
            tried.append((host, exc.ar))
            if first_error is None:
                first_error = exc
            continue
        settings["host"] = host
        settings["scheme"] = scheme
        if settings.get("remember"):
            app.store.save_settings()
        app.connected = True
        app.last_error = None
        try:
            app.devices = app.controller.devices()
            app.router_info = app.client.router_info
            app.last_poll = time.time()
        except RouterError:
            pass
        secs = app.client.last_login_seconds
        attempts = getattr(app.client, "login_attempts", 1)
        if secs is None:
            note = "اتوصلنا"
        elif secs < 1:
            note = "الراوتر رد في أقل من ثانية"
        else:
            note = "الراوتر رد في %g ثانية" % secs
        if attempts > 1:
            note += " (بعد محاولة سريعة الأولى مردّتش)"
        extra = ""
        if scheme == "http":
            extra = '<div class="muted">الراوتر ده بيفتح على http مش https، والتطبيق ظبط نفسه على كده.</div>'
        return ('<div class="card"><h2>تمام، لقيناه واتوصلنا</h2>'
                '<div class="flash ok">العنوان: %s · %s</div>%s'
                '<div class="muted">شايفين %d جهاز على الشبكة.</div>'
                '<a class="btn" href="/">افتح الأجهزة</a></div>') % (
                    esc(host), esc(note), extra, len(app.devices))

    if first_error is not None:
        app.last_error = first_error
    else:
        app.last_error = RouterError(
            "جربت العناوين اللي الموبايل شايفها ومفيش حاجة ردت. اتأكد إنك على واي فاي البيت، وإن الراوتر شغال.",
            "no open port among %s (phone ip %s, gateway %s)" % (order, net.get("ip"), net.get("gateway")),
            "network")
    app.connected = False
    tried_html = "".join(
        '<div class="row"><div style="direction:ltr;font-size:14px">%s</div><div>%s</div></div>' % (esc(h), esc(msg))
        for h, msg in tried[:6])
    return ('<div class="card"><h2>ملقيناش الراوتر</h2>'
            '<div class="flash err">%s</div>'
            '<div class="muted">العناوين اللي جربناها:</div>%s'
            '<div class="muted" style="margin-top:8px">لو تعرف عنوان الراوتر الصح، اكتبه في خانة العنوان فوق واضغط حفظ.</div>'
            '<button class="btn" onclick="start()">حاول تاني</button>'
            '<a class="btn alt" href="/diag">افتح التشخيص</a></div>') % (
                esc(app.last_error.ar), tried_html)


class Handler(_http_server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    app = None  # type: AppState

    def log_message(self, fmt, *args):
        pass

    # -- plumbing ----------------------------------------------------------
    def _send_html(self, text, code=200):
        body = text.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _send_json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False, indent=1).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _redirect(self, location):
        self.send_response(303)
        self.send_header("Location", location)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def _form(self):
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length).decode("utf-8", "replace") if length else ""
        return {k: v[0] for k, v in urllib.parse.parse_qs(raw, keep_blank_values=True).items()}

    def _flash_from_query(self, query):
        msg = (query.get("m") or [""])[0]
        kind = (query.get("k") or ["ok"])[0]
        return (kind, msg) if msg else None

    # -- dispatch ----------------------------------------------------------
    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        query = urllib.parse.parse_qs(parsed.query)
        path = parsed.path
        app = self.app
        try:
            if path == "/healthz":
                return self._send_json({"ok": True, "connected": app.connected,
                                        "devices": len(app.devices),
                                        "version": APP_VERSION})
            if path == "/diag.json":
                return self._send_json({"caps": app.controller.caps.as_dict(),
                                        "calls": app.diag.snapshot()[:80],
                                        "connected": app.connected,
                                        "error": (app.last_error.ar if app.last_error else None),
                                        "devices": [d.to_dict() for d in app.devices]})
            if not app.store.settings.get("password"):
                if path != "/settings":
                    return self._redirect("/settings?m=" + urllib.parse.quote("اكتب كلمة سر الراوتر الأول") + "&k=info")
            if path == "/":
                return self._send_html(render_shell(
                    "الراوتر", "/", _sub_title(app), "/frag/home",
                    loading="بجيب الأجهزة…", refresh_seconds=30, wait_ms=_wait_ms(app)))
            if path == "/frag/home":
                force = (query.get("force") or ["0"])[0] == "1"
                app.refresh(force=force)
                return self._send_html(render_home_fragment(app))
            if path == "/dev":
                mac = (query.get("mac") or [""])[0]
                frag = "/frag/device?mac=" + urllib.parse.quote(mac)
                if query.get("m"):
                    frag += "&m=" + urllib.parse.quote((query.get("m") or [""])[0])
                    frag += "&k=" + urllib.parse.quote((query.get("k") or ["ok"])[0])
                return self._send_html(render_shell(
                    "بيانات الجهاز", "/", _sub_title(app), frag,
                    loading="بجيب بيانات الجهاز…", wait_ms=_wait_ms(app)))
            if path == "/frag/device":
                mac = (query.get("mac") or [""])[0]
                force = (query.get("force") or ["0"])[0] == "1"
                app.refresh(force=force)
                return self._send_html(render_device_fragment(app, mac, self._flash_from_query(query)))
            if path == "/settings":
                test = (query.get("test") or ["0"])[0] == "1"
                return self._send_html(render_settings(app, self._flash_from_query(query),
                                                       test=test, wait_ms=_wait_ms(app)))
            if path == "/frag/connect":
                return self._send_html(connect_test(app))
            if path == "/frag/scan":
                net = detect_network()
                order = list(net.get("candidates") or [])[:8]
                return self._send_html(render_network_card(net, scan_hosts(order)))
            if path == "/diag":
                return self._send_html(render_diag(app, self._flash_from_query(query)))
            if path == "/help":
                return self._send_html(render_help(app))
            return self._send_html(render_error(app, RouterError("الصفحة دي مش موجودة.", path), "/"), 404)
        except RouterError as exc:
            return self._send_html(render_error(app, exc, "/"), 200)
        except Exception as exc:  # never show a stack trace to him
            app.diag.add("GET", path, 0, "", "", "unhandled: %r" % exc, False)
            return self._send_html(render_error(app, RouterError(
                "حصلت مشكلة مش متوقعة. جرّب تاني، ولو بتتكرر ابعت صورة التشخيص.",
                traceback.format_exc()[-1500:]), "/"), 200)

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        app = self.app
        form = self._form()
        try:
            if path == "/settings":
                return self._save_settings(app, form)
            if path == "/dev/speed":
                return self._dev_speed(app, form)
            if path == "/dev/priority":
                return self._dev_priority(app, form)
            if path == "/dev/cap":
                return self._dev_cap(app, form)
            if path == "/dev/block":
                return self._dev_block(app, form)
            if path == "/dev/reset":
                return self._dev_reset(app, form)
            if path == "/diag/clear":
                app.diag.clear()
                return self._redirect("/diag?m=" + urllib.parse.quote("اتنضف") + "&k=ok")
            return self._redirect("/")
        except RouterError as exc:
            mac = form.get("mac", "")
            app.diag.add("POST", path, 0, json.dumps(form), "", "RouterError: %s" % exc.ar, False)
            if mac:
                return self._redirect("/dev?mac=%s&m=%s&k=err" % (urllib.parse.quote(mac), urllib.parse.quote(exc.ar)))
            return self._send_html(render_error(app, exc, "/settings"), 200)
        except Exception as exc:
            app.diag.add("POST", path, 0, json.dumps(form), "", "unhandled: %r" % exc, False)
            mac = form.get("mac", "")
            msg = "حصلت مشكلة مش متوقعة: %s" % exc
            if mac:
                return self._redirect("/dev?mac=%s&m=%s&k=err" % (urllib.parse.quote(mac), urllib.parse.quote(msg)))
            return self._send_html(render_error(app, RouterError(msg, traceback.format_exc()[-1500:]), "/"), 200)

    # -- actions -----------------------------------------------------------
    def _save_settings(self, app, form):
        host = (form.get("host") or "").strip() or "192.168.1.1"
        password = form.get("password") or ""
        remember = bool(form.get("remember"))
        try:
            timeout = int(float(form.get("timeout") or 30))
        except Exception:
            timeout = 30
        timeout = max(5, min(120, timeout))
        app.store.settings.update({"host": host, "password": password,
                                   "remember": remember, "timeout": timeout})
        if remember:
            app.store.save_settings()
        app.client.host = host
        app.client.password = password
        app.client.timeout = timeout
        app.client.logged_in = False
        app.client.cookie = None
        app.client.csrf = None
        app.client.last_login_seconds = None
        app.client.scheme = "https" if not app.client.port else app.client.scheme
        app.connected = False
        app.last_error = None
        # the browser runs the actual test from /settings?test=1, so this POST never hangs
        return self._redirect("/settings?test=1")

    def _dev_speed(self, app, form):
        mac = mac_norm(form.get("mac", ""))
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac or ""):
            return self._redirect("/?m=%s&k=err" % urllib.parse.quote("الجهاز مش معروف، ارجع للأجهزة واختار جهاز تاني"))
        down = float(form.get("down") or 0)
        up = float(form.get("up") or 0)
        notes = []
        st = app.store.device_state(mac)
        if up > 0:
            res = app.controller.set_upload_limit(mac, int(round(up * 1024)))
            notes.append("حد الرفع اتظبط على %g ميجا" % up)
            st["limit_up_mbps"] = up
        else:
            try:
                app.controller.set_upload_limit(mac, 0)
            except RouterError:
                pass
            st["limit_up_mbps"] = 0
            notes.append("حد الرفع اتشال")
        if down > 0:
            try:
                app.controller.set_download_limit(mac, int(round(down * 1024)))
                notes.append("وحد التحميل على %g ميجا" % down)
                st["limit_down_mbps"] = down
            except RouterError as exc:
                notes.append("حد التحميل مش متاح على الفيرموير ده (%s)" % exc.ar)
                st["limit_down_mbps"] = 0
        else:
            st["limit_down_mbps"] = 0
        app.store.save_state()
        app.refresh()
        return self._redirect("/dev?mac=%s&m=%s&k=ok" % (urllib.parse.quote(mac), urllib.parse.quote(" · ".join(notes))))

    def _dev_priority(self, app, form):
        mac = mac_norm(form.get("mac", ""))
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac or ""):
            return self._redirect("/?m=%s&k=err" % urllib.parse.quote("الجهاز مش معروف، ارجع للأجهزة واختار جهاز تاني"))
        on = (form.get("on") or "1") == "1"
        res = app.controller.set_priority(mac, on)
        st = app.store.device_state(mac)
        st["priority"] = on
        app.store.save_state()
        app.refresh()
        msg = ("أولوية الألعاب اتشغلت (أولوية %s)" % res.get("priority_value")) if on else "أولوية الألعاب اتقفلت"
        return self._redirect("/dev?mac=%s&m=%s&k=ok" % (urllib.parse.quote(mac), urllib.parse.quote(msg)))

    def _dev_cap(self, app, form):
        mac = mac_norm(form.get("mac", ""))
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac or ""):
            return self._redirect("/?m=%s&k=err" % urllib.parse.quote("الجهاز مش معروف، ارجع للأجهزة واختار جهاز تاني"))
        gb = float(form.get("gb") or 0)
        st = app.store.device_state(mac)
        seeded = False
        if gb and (st.get("total_rx", 0) + st.get("total_tx", 0)) == 0:
            for dev in app.devices:
                if dev.mac == mac:
                    st["total_rx"] = dev.rx
                    st["total_tx"] = dev.tx
                    st["last_rx"] = dev.rx
                    st["last_tx"] = dev.tx
                    seeded = True
                    break
        st["limit_gb"] = gb
        if gb == 0 and st.get("blocked_by_app"):
            try:
                app.controller.unblock(mac)
            except RouterError:
                pass
            st["blocked_by_app"] = False
        app.store.save_state()
        app.refresh()
        if not gb:
            msg = "الحد اتشال"
        elif seeded:
            msg = "الحد اتظبط على %g جيجا، وحسبت من استهلاك الراوتر الحالي" % gb
        else:
            msg = "الحد اتظبط على %g جيجا" % gb
        return self._redirect("/dev?mac=%s&m=%s&k=ok" % (urllib.parse.quote(mac), urllib.parse.quote(msg)))

    def _dev_block(self, app, form):
        mac = mac_norm(form.get("mac", ""))
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac or ""):
            return self._redirect("/?m=%s&k=err" % urllib.parse.quote("الجهاز مش معروف، ارجع للأجهزة واختار جهاز تاني"))
        action = form.get("action") or "block"
        st = app.store.device_state(mac)
        if action == "block":
            app.controller.block(mac)
            st["blocked_by_app"] = True
            msg = "الجهاز اتحجب عن النت"
        else:
            app.controller.unblock(mac)
            st["blocked_by_app"] = False
            msg = "الجهاز رجع للنت"
        app.store.save_state()
        app.refresh()
        return self._redirect("/dev?mac=%s&m=%s&k=ok" % (urllib.parse.quote(mac), urllib.parse.quote(msg)))

    def _dev_reset(self, app, form):
        mac = mac_norm(form.get("mac", ""))
        if not re.match(r"^([0-9A-F]{2}:){5}[0-9A-F]{2}$", mac or ""):
            return self._redirect("/?m=%s&k=err" % urllib.parse.quote("الجهاز مش معروف، ارجع للأجهزة واختار جهاز تاني"))
        st = app.store.device_state(mac)
        if st.get("blocked_by_app"):
            try:
                app.controller.unblock(mac)
            except RouterError:
                pass
        app.store.reset_device_usage(mac)
        app.refresh()
        return self._redirect("/dev?mac=%s&m=%s&k=ok" % (urllib.parse.quote(mac), urllib.parse.quote("العدّاد اتصفّر والحجب اتفك")))


# ----------------------------------------------------------------------------
# Poller + startup
# ----------------------------------------------------------------------------

class Poller(threading.Thread):
    def __init__(self, app, interval=20):
        threading.Thread.__init__(self, daemon=True)
        self.app = app
        self.interval = interval

    def run(self):
        while True:
            try:
                self.app.refresh(blocking=False)
                blocked = self.app.controller.enforce_caps(self.app.devices)
                if blocked:
                    self.app.poll_note = "اتحجب %d جهاز بسبب حد الجيجا" % len(blocked)
            except Exception:
                pass
            time.sleep(self.interval)


def build_app(settings, mock=None, state_dir=None):
    diag = DiagLog()
    try:
        timeout = max(5, min(120, int(settings.get("timeout") or 30)))
    except Exception:
        timeout = 30
    client = RouterClient(host=settings.get("host", "192.168.1.1"),
                          password=settings.get("password", ""),
                          user=settings.get("user", "admin"),
                          scheme=settings.get("scheme", "https"),
                          port=settings.get("port") or None,
                          diag=diag, timeout=timeout)
    if state_dir:
        store = Store(state_file=os.path.join(state_dir, "state.json"),
                      settings_file=os.path.join(state_dir, "settings.json"))
    else:
        store = Store()
    for key, value in settings.items():
        if value not in (None, ""):
            store.settings[key] = value
    if not store.settings.get("host") and not store.settings.get("port"):
        net = detect_network()
        guess = net.get("gateway") or (net.get("candidates") or [""])[0]
        if guess:
            store.settings["host"] = guess
    controller = Controller(client, store)
    return AppState(client, store, controller, diag, mock=mock)


def _existing_instance(port):
    """True when an older copy of this app already answers on that port."""
    try:
        import urllib.request as _urlreq
        with _urlreq.urlopen("http://127.0.0.1:%d/healthz" % port, timeout=2) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
        return bool(data.get("version"))
    except Exception:
        return False


def run_server(app, port=8765, tries=12):
    if _existing_instance(port):
        print("")
        print("  فيه نسخة من التطبيق شغالة بالفعل على البورت %d." % port)
        print("  تقدر تفتحها على طول: http://127.0.0.1:%d/" % port)
        print("  ولو عايز تشغّل النسخة الجديدة: اضغط Ctrl+C في Termux الأول، وبعدين شغّل السطر تاني.")
        print("")
        return 0
    handler = type("BoundHandler", (Handler,), {"app": app})
    server = None
    last_error = None
    for offset in range(tries):
        try:
            server = _http_server.ThreadingHTTPServer(("127.0.0.1", port + offset), handler)
            port = port + offset
            break
        except OSError as exc:
            last_error = exc
            continue
    if server is None:
        print("مش قادر أفتح بورت على الموبايل: %s" % last_error)
        return 1
    server.daemon_threads = True
    Poller(app, interval=30).start()
    url = "http://127.0.0.1:%d/" % port
    print("")
    print("  ✅ التطبيق شغال")
    print("  افتح المتصفح على العنوان ده:")
    print("")
    print("      %s" % url)
    print("")
    print("  سيب Termux مفتوح. عشان تقفله: دوس Ctrl+C")
    print("")
    sys.stdout.flush()
    try:
        server.serve_forever(poll_interval=0.2)
    except KeyboardInterrupt:
        print("\nقفلنا التطبيق.")
    finally:
        server.server_close()
    return 0


# ----------------------------------------------------------------------------
# Self test and command line
# ----------------------------------------------------------------------------

def _check(results, name, condition, detail=""):
    results.append((name, bool(condition), detail))
    print(("  ✅ " if condition else "  ❌ ") + name + (("  <- " + str(detail)) if (detail and not condition) else ""))


def selftest(verbose=True):
    results = []
    print("== اختبارات داخلية ==")
    # crypto
    k128 = binascii.unhexlify("000102030405060708090a0b0c0d0e0f")
    k256 = binascii.unhexlify("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
    pt = binascii.unhexlify("00112233445566778899aabbccddeeff")
    ct = AES(k128).encrypt_block(pt)
    _check(results, "AES-128 FIPS-197", binascii.hexlify(ct).decode() == "69c4e0d86a7b0430d8cdb78070b4c55a",
           binascii.hexlify(ct).decode())
    _check(results, "AES-128 decrypt", AES(k128).decrypt_block(ct) == pt)
    ct2 = AES(k256).encrypt_block(pt)
    _check(results, "AES-256 FIPS-197", binascii.hexlify(ct2).decode() == "8ea2b7ca516745bfeafc49904b496089",
           binascii.hexlify(ct2).decode())
    _check(results, "AES-256 decrypt", AES(k256).decrypt_block(ct2) == pt)
    nist_key = binascii.unhexlify("2b7e151628aed2a6abf7158809cf4f3c")
    nist_iv = binascii.unhexlify("000102030405060708090a0b0c0d0e0f")
    nist_pt = binascii.unhexlify("6bc1bee22e409f96e93d7e117393172a")
    nist_ct = aes_cbc_encrypt(nist_key, nist_iv, nist_pt)
    _check(results, "AES-CBC NIST SP800-38A",
           binascii.hexlify(nist_ct[:16]).decode() == "7649abac8119b246cee98e9b12e9197d")
    msg = b"x" * 100
    _check(results, "CBC roundtrip", aes_cbc_decrypt(k256, nist_iv, aes_cbc_encrypt(k256, nist_iv, msg)) == msg)
    _check(results, "PKCS7 padding", len(aes_cbc_encrypt(k256, nist_iv, b"12345")) == 16)

    # rsa
    n, e, d = _pkcs8_numbers(MOCK_PRIVATE_PEM)
    cipher = rsa_encrypt_pkcs1(MOCK_PUBLIC_PEM, b"hello")
    _check(results, "RSA PKCS#1 roundtrip", rsa_decrypt_pkcs1(n, d, cipher) == b"hello")
    _check(results, "RSA key parse (SPKI)", parse_rsa_public_key(MOCK_PUBLIC_PEM)[1] == 65537)

    # device typing
    cases = [("android-dhcp-14", "Sherif-Poco", "phone"),
             ("MSFT 5.0", "DESKTOP-7K2M", "computer"),
             ("atvbox-4403-czsk", "Living-TV", "tv"),
             ("XEROX Network Printer", "", "printer"),
             ("tapo-camera", "Tapo-Cam", "iot")]
    ok = all(guess_type(v, h) == want for v, h, want in cases)
    _check(results, "device type detection", ok,
           [(v, guess_type(v, h)) for v, h, want in cases])

    # parsing
    devices = parse_lanhosts([{"lanhosts": MOCK_HOSTS}])
    _check(results, "lanhosts parsing", len(devices) == len(MOCK_HOSTS) and devices[0].mac == "A4:B1:C2:11:22:33")
    _check(results, "byte formatting", human_bytes(1024 ** 3) == "1.0 جيجا", human_bytes(1024 ** 3))

    # quota deltas including a router reboot
    tmpdir = tempfile.mkdtemp(prefix="routerselftest-")
    store = Store(state_file=os.path.join(tmpdir, "state.json"),
                  settings_file=os.path.join(tmpdir, "settings.json"))
    dev1 = Device(mac="AA:BB:CC:DD:EE:01", name="t", rx=1000, tx=500)
    store.add_usage([dev1])
    dev1.rx, dev1.tx = 3000, 900
    store.add_usage([dev1])
    st = store.device_state("AA:BB:CC:DD:EE:01")
    _check(results, "usage adds deltas", (st["total_rx"], st["total_tx"]) == (2000, 400),
           (st["total_rx"], st["total_tx"]))
    dev1.rx, dev1.tx = 50, 10  # router rebooted: counters restarted
    store.add_usage([dev1])
    _check(results, "counter reset handled", st["total_rx"] == 2050, st["total_rx"])

    # end to end against the mock
    mock = MockRouter().start()
    try:
        diag = DiagLog()
        client = RouterClient(host="127.0.0.1", password="testpass", scheme="http",
                              port=mock.port, diag=diag)
        client.login()
        _check(results, "login handshake", client.logged_in and bool(client.csrf))
        app = AppState(client, store, Controller(client, store), diag, mock=mock)
        devs = app.refresh()
        _check(results, "devices through mock", len(devs) == len(MOCK_HOSTS), len(devs))
        caps = app.controller.probe(force=True)
        _check(results, "qos discovery", caps.has("qos_queue") and caps.has("qos_class"))
        mac = "A4:B1:C2:11:22:33"
        res = app.controller.set_upload_limit(mac, 2048)
        _check(results, "upload limit written", res.get("verified_rate") == 2048, res)
        res = app.controller.set_priority(mac, True)
        _check(results, "gaming priority written", res.get("priority_value") == 1, res)
        res = app.controller.set_download_limit(mac, 4096)
        _check(results, "download limit written", res.get("policer_index") is not None, res)
        res = app.controller.block(mac)
        _check(results, "block written", res.get("how") == "paren_ctl", res)
        res = app.controller.unblock(mac)
        _check(results, "unblock written", res.get("removed"), res)
        # cap enforcement
        st2 = store.device_state(mac)
        st2["limit_gb"] = 1
        st2["total_rx"] = 2 * 1024 ** 3  # 2 GB used, cap 1 GB
        store.save_state()
        blocked = app.controller.enforce_caps(devs)
        _check(results, "cap enforcement blocks", mac in blocked, blocked)
        store.reset_device_usage(mac)
        _check(results, "reset clears usage", store.usage_gb(mac) == 0)
        # wrong password
        bad = RouterClient(host="127.0.0.1", password="wrong", scheme="http", port=mock.port, diag=diag)
        try:
            bad.login()
            _check(results, "wrong password rejected", False)
        except RouterError as exc:
            _check(results, "wrong password rejected", exc.kind == "auth", exc.ar)
        # session re-login after expiry
        mock.session = None
        devs2 = app.controller.devices()
        _check(results, "auto re-login after session loss", len(devs2) == len(MOCK_HOSTS))
    finally:
        mock.stop()

    # firmware without the JSON API
    mock2 = MockRouter(api_present=False).start()
    try:
        client2 = RouterClient(host="127.0.0.1", password="testpass", scheme="http",
                               port=mock2.port, diag=DiagLog())
        try:
            client2.login()
            _check(results, "missing API fails soft", False)
        except RouterError as exc:
            _check(results, "missing API fails soft", "JSON" in exc.ar or "الواجهة" in exc.ar, exc.ar)
    finally:
        mock2.stop()

    passed = sum(1 for _, ok, _ in results if ok)
    print("\n== النتيجة: %d/%d ==" % (passed, len(results)))
    return 0 if passed == len(results) else 1


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--selftest" in argv:
        return selftest()
    port = 8765
    if "--port" in argv:
        try:
            port = int(argv[argv.index("--port") + 1])
        except Exception:
            pass
    mock = None
    settings = dict(DEFAULT_SETTINGS)
    store_pre = Store()
    settings.update(store_pre.settings)
    if "--mock" in argv or "--demo" in argv:
        api_present = "--no-api" not in argv
        mock = MockRouter(api_present=api_present).start()
        settings.update({"host": "127.0.0.1", "scheme": "http", "port": mock.port,
                         "password": "testpass", "user": "admin", "mock": True})
        print("وضع التجربة: راوتر وهمي على 127.0.0.1:%d" % mock.port)
    app = build_app(settings, mock=mock)
    try:
        app.refresh()
        if app.connected:
            app.controller.probe()
    except Exception:
        pass
    return run_server(app, port=port)


if __name__ == "__main__":
    sys.exit(main())
