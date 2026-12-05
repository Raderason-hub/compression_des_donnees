#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Compression de données : interface graphique Tkinter (Windows, Python 3.8+)

Techniques : Zstandard, Zlib, LZip, AVIF, DjVu, WMA, DTS, E-AC-3, VP8
Données    : texte, image, audio (WAV PCM 16 bits)

AUCUNE bibliothèque tierce et AUCUN module de compression (zlib, lzma, gzip,
PIL, numpy, scipy...) : tout est réécrit ici avec la bibliothèque standard
uniquement (math, struct, wave, tkinter...).

IMPORTANT : ce sont des implémentations pédagogiques fidèles aux PRINCIPES de
chaque technique, pas des clones compatibles bit à bit avec les formats réels.
 - Zlib      : vrai format zlib/DEFLATE (LZ77 + Huffman fixe, adler32). Le
               décodeur lit aussi les blocs Huffman dynamiques (utile pour PNG).
 - Zstandard : séquences LZ77 (litlen, matchlen, offset), offsets répétés,
               littéraux et séquences codés par codeur à intervalles adaptatif.
 - LZip      : LZ77 + codeur d'intervalles binaire adaptatif de type LZMA,
               contexte d'ordre 1 pour les littéraux, offset répété, CRC32.
 - VP8       : prédiction intra (DC/V/H/TM) sur blocs 4x4, DCT 4x4, quantification
               uniforme, codage arithmétique booléen adaptatif, chroma 4:2:0.
 - AVIF      : (AV1 intra) blocs 8x8, prédiction DC/V/H/Paeth/Smooth, DCT 8x8,
               quantification pondérée en fréquence, filtre de déblocage.
 - DjVu      : (IW44) ondelettes par lifting 5/3 sur 5 niveaux au plus,
               quantification par sous-bande, codage arithmétique contextuel.
 - WMA       : MDCT 1024, facteurs d'échelle par bande, quantification,
               codage entropique adaptatif.
 - DTS       : banque de 32 sous-bandes (MDCT 32) + ADPCM par sous-bande.
 - E-AC-3    : MDCT 256 (fenêtre KBD), exposants + mantisses (virgule flottante
               par blocs), allocation de bits, stéréo mid/side.
"""
import math
import cmath
import struct
import time
import threading
import queue
import os
import sys
import wave
from array import array
import subprocess
import shutil
import tempfile
import traceback
from bisect import bisect_right

try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    HAS_TK = True
except ImportError:          # permet d'importer le moteur sans Tkinter
    HAS_TK = False

    class _NoTk:
        Frame = object
        Tk = object
        TclError = Exception
    tk = ttk = _NoTk()

try:
    from PIL import Image as PILImage      # facultatif : lecture d'autres formats d'image
except ImportError:
    PILImage = None

try:
    import winsound          # Windows uniquement (lecture audio)
except ImportError:
    winsound = None


# =============================================================================
# 1. Sommes de contrôle
# =============================================================================
_CRC_TABLE = []
for _n in range(256):
    _c = _n
    for _ in range(8):
        _c = (_c >> 1) ^ 0xEDB88320 if _c & 1 else _c >> 1
    _CRC_TABLE.append(_c)


def crc32(data, crc=0):
    c = crc ^ 0xFFFFFFFF
    tbl = _CRC_TABLE
    for b in data:
        c = tbl[(c ^ b) & 0xFF] ^ (c >> 8)
    return c ^ 0xFFFFFFFF


def adler32(data):
    a, b = 1, 0
    for i in range(0, len(data), 5552):
        for x in data[i:i + 5552]:
            a += x
            b += a
        a %= 65521
        b %= 65521
    return (b << 16) | a


# =============================================================================
# 2. Codeur d'intervalles binaire adaptatif (style LZMA) + modèles d'entiers
# =============================================================================
class RCEnc:
    def __init__(self):
        self.low = 0
        self.range = 0xFFFFFFFF
        self.cache = 0
        self.cache_size = 1
        self.out = bytearray()

    def _shift_low(self):
        if self.low < 0xFF000000 or self.low >= (1 << 32):
            carry = self.low >> 32
            temp = self.cache
            while True:
                self.out.append((temp + carry) & 0xFF)
                temp = 0xFF
                self.cache_size -= 1
                if self.cache_size == 0:
                    break
            self.cache = (self.low >> 24) & 0xFF
        self.cache_size += 1
        self.low = (self.low & 0x00FFFFFF) << 8

    def bit(self, probs, i, bit):
        p = probs[i]
        bound = (self.range >> 11) * p
        if bit:
            self.low += bound
            self.range -= bound
            probs[i] = p - (p >> 5)
        else:
            self.range = bound
            probs[i] = p + ((2048 - p) >> 5)
        while self.range < 0x1000000:
            self.range = (self.range << 8) & 0xFFFFFFFF
            self._shift_low()

    def direct(self, value, nbits):
        for i in range(nbits - 1, -1, -1):
            self.range >>= 1
            if (value >> i) & 1:
                self.low += self.range
            while self.range < 0x1000000:
                self.range = (self.range << 8) & 0xFFFFFFFF
                self._shift_low()

    def finish(self):
        for _ in range(5):
            self._shift_low()
        return bytes(self.out)


class RCDec:
    def __init__(self, data, pos=0):
        self.data = data
        self.n = len(data)
        self.code = int.from_bytes(bytes(data[pos + 1:pos + 5]).ljust(4, b'\0'), 'big')
        self.pos = pos + 5
        self.range = 0xFFFFFFFF

    def _next(self):
        p = self.pos
        self.pos = p + 1
        return self.data[p] if p < self.n else 0

    def bit(self, probs, i):
        p = probs[i]
        bound = (self.range >> 11) * p
        if self.code < bound:
            self.range = bound
            probs[i] = p + ((2048 - p) >> 5)
            b = 0
        else:
            self.code -= bound
            self.range -= bound
            probs[i] = p - (p >> 5)
            b = 1
        while self.range < 0x1000000:
            self.range = (self.range << 8) & 0xFFFFFFFF
            self.code = ((self.code << 8) | self._next()) & 0xFFFFFFFF
        return b

    def direct(self, nbits):
        r = 0
        for _ in range(nbits):
            self.range >>= 1
            if self.code >= self.range:
                self.code -= self.range
                b = 1
            else:
                b = 0
            r = (r << 1) | b
            while self.range < 0x1000000:
                self.range = (self.range << 8) & 0xFFFFFFFF
                self.code = ((self.code << 8) | self._next()) & 0xFFFFFFFF
        return r


class IntModel:
    """Modèle adaptatif d'entiers (Exp-Golomb à bits modélisés), nctx contextes."""
    def __init__(self, nctx=1):
        self.u = [[1024] * 41 for _ in range(nctx)]
        self.m = [[1024] * 123 for _ in range(nctx)]


def enc_uint(rc, mdl, ctx, v):
    x = v + 1
    n = x.bit_length() - 1
    u = mdl.u[ctx]
    for i in range(n):
        rc.bit(u, i, 1)
    rc.bit(u, n, 0)
    if n:
        mm = mdl.m[ctx]
        b1 = (x >> (n - 1)) & 1
        rc.bit(mm, n * 3, b1)
        if n > 1:
            rc.bit(mm, n * 3 + 1 + b1, (x >> (n - 2)) & 1)
            if n > 2:
                rc.direct(x & ((1 << (n - 2)) - 1), n - 2)


def dec_uint(rd, mdl, ctx):
    u = mdl.u[ctx]
    n = 0
    while rd.bit(u, n):
        n += 1
        if n >= 40:
            raise ValueError("flux corrompu")
    if n == 0:
        return 0
    mm = mdl.m[ctx]
    b1 = rd.bit(mm, n * 3)
    x = 2 | b1
    if n > 1:
        x = (x << 1) | rd.bit(mm, n * 3 + 1 + b1)
        if n > 2:
            x = (x << (n - 2)) | rd.direct(n - 2)
    return x - 1


def enc_sint(rc, mdl, ctx, v):
    enc_uint(rc, mdl, ctx, -v if v < 0 else v)
    if v:
        rc.direct(1 if v < 0 else 0, 1)


def dec_sint(rd, mdl, ctx):
    a = dec_uint(rd, mdl, ctx)
    if a and rd.direct(1):
        return -a
    return a


_NCTX = [0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4] + [5] * 16


def nctx(s):
    return _NCTX[s] if s < 33 else 5


# =============================================================================
# 3. Recherche de répétitions LZ77 (commune à Zlib / Zstandard / LZip)
# =============================================================================
def lz77_parse(data, window, minlen, maxlen, depth):
    n = len(data)
    head = {}
    hg = head.get
    prev = [-1] * n
    toks = []
    i = 0
    end = n - 2
    while i < n:
        bl = 0
        bd = 0
        if i < end:
            key = (data[i] << 16) | (data[i + 1] << 8) | data[i + 2]
            j = hg(key, -1)
            prev[i] = j
            head[key] = i
            lim = maxlen if maxlen < n - i else n - i
            ch = depth
            while j >= 0 and ch > 0:
                dist = i - j
                if dist > window:
                    break
                if bl < lim and data[j + bl] == data[i + bl]:
                    l = 0
                    while l < lim and data[j + l] == data[i + l]:
                        l += 1
                    if l > bl:
                        bl = l
                        bd = dist
                        if l >= lim:
                            break
                j = prev[j]
                ch -= 1
        if bl >= minlen and not (bl == 3 and bd > 4096):
            toks.append((bl, bd))
            e = i + bl
            if e > end:
                e = end
            for k in range(i + 1, e):
                kk = (data[k] << 16) | (data[k + 1] << 8) | data[k + 2]
                prev[k] = hg(kk, -1)
                head[kk] = k
            i += bl
        else:
            toks.append(data[i])
            i += 1
    return toks


# =============================================================================
# 4. ZLIB / DEFLATE
# =============================================================================
_LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59,
             67, 83, 99, 115, 131, 163, 195, 227, 258]
_LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4,
              5, 5, 5, 5, 0]
_DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513,
              769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
_DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10,
               11, 11, 12, 12, 13, 13]
_LENCODE = [0] * 259
for _l in range(3, 259):
    _LENCODE[_l] = bisect_right(_LEN_BASE, _l) - 1


def _rev(v, nb):
    r = 0
    for _ in range(nb):
        r = (r << 1) | (v & 1)
        v >>= 1
    return r


def _fixed_code(s):
    if s < 144:
        return 0x30 + s, 8
    if s < 256:
        return 0x190 + (s - 144), 9
    if s < 280:
        return s - 256, 7
    return 0xC0 + (s - 280), 8


_FIXLIT = [(_rev(c, nb), nb) for c, nb in (_fixed_code(s) for s in range(288))]


class BitWriterLSB:
    def __init__(self):
        self.out = bytearray()
        self.buf = 0
        self.n = 0

    def write(self, v, nb):
        self.buf |= v << self.n
        self.n += nb
        while self.n >= 8:
            self.out.append(self.buf & 0xFF)
            self.buf >>= 8
            self.n -= 8

    def flush(self):
        if self.n:
            self.out.append(self.buf & 0xFF)
            self.buf = 0
            self.n = 0


class BitReaderLSB:
    def __init__(self, data, pos=0):
        self.d = data
        self.p = pos
        self.buf = 0
        self.n = 0

    def bits(self, nb):
        while self.n < nb:
            self.buf |= (self.d[self.p] if self.p < len(self.d) else 0) << self.n
            self.p += 1
            self.n += 8
        v = self.buf & ((1 << nb) - 1)
        self.buf >>= nb
        self.n -= nb
        return v


def deflate_compress(data):
    bw = BitWriterLSB()
    bw.write(1, 1)          # BFINAL
    bw.write(1, 2)          # BTYPE = 01 : Huffman fixe
    for t in lz77_parse(data, 32768, 3, 258, 32):
        if t.__class__ is int:
            c, nb = _FIXLIT[t]
            bw.write(c, nb)
        else:
            ln, dist = t
            lc = _LENCODE[ln]
            c, nb = _FIXLIT[257 + lc]
            bw.write(c, nb)
            if _LEN_EXTRA[lc]:
                bw.write(ln - _LEN_BASE[lc], _LEN_EXTRA[lc])
            dc = bisect_right(_DIST_BASE, dist) - 1
            bw.write(_rev(dc, 5), 5)
            if _DIST_EXTRA[dc]:
                bw.write(dist - _DIST_BASE[dc], _DIST_EXTRA[dc])
    c, nb = _FIXLIT[256]
    bw.write(c, nb)
    bw.flush()
    return bytes(bw.out)


def _huff(lengths):
    count = [0] * 16
    for l in lengths:
        count[l] += 1
    offs = [0] * 16
    for i in range(1, 15):
        offs[i + 1] = offs[i] + count[i]
    symbol = [0] * len(lengths)
    for s, l in enumerate(lengths):
        if l:
            symbol[offs[l]] = s
            offs[l] += 1
    return count, symbol


def _hdecode(br, h):
    count, symbol = h
    code = first = index = 0
    for l in range(1, 16):
        code |= br.bits(1)
        c = count[l]
        if code - c < first:
            return symbol[index + (code - first)]
        index += c
        first += c
        first <<= 1
        code <<= 1
    raise ValueError("code Huffman invalide")


_FIXED_LIT_H = _huff([8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
_FIXED_DIST_H = _huff([5] * 30)
_CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def inflate(data, pos=0):
    br = BitReaderLSB(data, pos)
    out = bytearray()
    while True:
        final = br.bits(1)
        typ = br.bits(2)
        if typ == 0:
            br.buf = 0
            br.n = 0
            ln = data[br.p] | (data[br.p + 1] << 8)
            br.p += 4
            out += data[br.p:br.p + ln]
            br.p += ln
        elif typ in (1, 2):
            if typ == 1:
                lh, dh = _FIXED_LIT_H, _FIXED_DIST_H
            else:
                hlit = br.bits(5) + 257
                hdist = br.bits(5) + 1
                hclen = br.bits(4) + 4
                cl = [0] * 19
                for i in range(hclen):
                    cl[_CL_ORDER[i]] = br.bits(3)
                clh = _huff(cl)
                lens = []
                while len(lens) < hlit + hdist:
                    s = _hdecode(br, clh)
                    if s < 16:
                        lens.append(s)
                    elif s == 16:
                        lens += [lens[-1]] * (3 + br.bits(2))
                    elif s == 17:
                        lens += [0] * (3 + br.bits(3))
                    else:
                        lens += [0] * (11 + br.bits(7))
                lh = _huff(lens[:hlit])
                dh = _huff(lens[hlit:hlit + hdist])
            while True:
                sym = _hdecode(br, lh)
                if sym < 256:
                    out.append(sym)
                elif sym == 256:
                    break
                else:
                    sym -= 257
                    ln = _LEN_BASE[sym] + br.bits(_LEN_EXTRA[sym])
                    ds = _hdecode(br, dh)
                    dist = _DIST_BASE[ds] + br.bits(_DIST_EXTRA[ds])
                    st = len(out) - dist
                    if dist >= ln:
                        out += out[st:st + ln]
                    else:
                        for k in range(ln):
                            out.append(out[st + k])
        else:
            raise ValueError("bloc DEFLATE invalide")
        if final:
            break
    return bytes(out), br.p


def zlib_compress(data):
    return b'\x78\x9c' + deflate_compress(data) + struct.pack('>I', adler32(data))


def zlib_decompress(blob):
    if len(blob) < 6 or (blob[0] & 0x0F) != 8 or ((blob[0] << 8) | blob[1]) % 31:
        raise ValueError("en-tête zlib invalide")
    out, p = inflate(blob, 2)
    if struct.unpack_from('>I', blob, p)[0] != adler32(out):
        raise ValueError("adler32 incorrect")
    return out


def zlib_store(data):
    """Zlib sans compression (blocs 'stockés') : utilisé pour écrire des PNG."""
    out = bytearray(b'\x78\x01')
    n = len(data)
    i = 0
    if n == 0:
        out += b'\x01\x00\x00\xff\xff'
    while i < n:
        blk = data[i:i + 65535]
        i += len(blk)
        out += bytes([1 if i >= n else 0]) + struct.pack('<HH', len(blk), len(blk) ^ 0xFFFF) + blk
    out += struct.pack('>I', adler32(data))
    return bytes(out)


# =============================================================================
# 5. LZip (LZ77 + codeur d'intervalles adaptatif de type LZMA)
# =============================================================================
def lzip_compress(data):
    n = len(data)
    rc = RCEnc()
    is_match = [1024] * 2
    is_rep = [1024]
    lit = [[1024] * 256 for _ in range(8)]
    len_m = IntModel(1)
    dist_m = IntModel(3)
    prevb = 0
    state = 0
    rep0 = 0
    pos = 0
    for t in lz77_parse(data, 1 << 20, 3, 273, 24):
        if t.__class__ is int:
            rc.bit(is_match, state, 0)
            probs = lit[prevb >> 5]
            m = 1
            for i in range(7, -1, -1):
                b = (t >> i) & 1
                rc.bit(probs, m, b)
                m = (m << 1) | b
            prevb = t
            state = 0
            pos += 1
        else:
            ln, dist = t
            rc.bit(is_match, state, 1)
            enc_uint(rc, len_m, 0, ln - 3)
            if dist == rep0:
                rc.bit(is_rep, 0, 1)
            else:
                rc.bit(is_rep, 0, 0)
                enc_uint(rc, dist_m, 0 if ln <= 4 else (1 if ln <= 8 else 2), dist - 1)
                rep0 = dist
            pos += ln
            prevb = data[pos - 1]
            state = 1
    return b'LZIP\x01\x12' + struct.pack('<QI', n, crc32(data)) + rc.finish()


def lzip_decompress(blob):
    if blob[:4] != b'LZIP':
        raise ValueError("signature LZip absente")
    n, crc = struct.unpack_from('<QI', blob, 6)
    rd = RCDec(blob, 18)
    is_match = [1024] * 2
    is_rep = [1024]
    lit = [[1024] * 256 for _ in range(8)]
    len_m = IntModel(1)
    dist_m = IntModel(3)
    out = bytearray()
    prevb = 0
    state = 0
    rep0 = 0
    while len(out) < n:
        if rd.bit(is_match, state) == 0:
            probs = lit[prevb >> 5]
            m = 1
            while m < 256:
                m = (m << 1) | rd.bit(probs, m)
            prevb = m & 0xFF
            out.append(prevb)
            state = 0
        else:
            ln = dec_uint(rd, len_m, 0) + 3
            if rd.bit(is_rep, 0) == 0:
                rep0 = dec_uint(rd, dist_m, 0 if ln <= 4 else (1 if ln <= 8 else 2)) + 1
            st = len(out) - rep0
            if st < 0:
                raise ValueError("flux LZip corrompu")
            if rep0 >= ln:
                out += out[st:st + ln]
            else:
                for k in range(ln):
                    out.append(out[st + k])
            prevb = out[-1]
            state = 1
    out = bytes(out[:n])
    if crc32(out) != crc:
        raise ValueError("CRC32 LZip incorrect")
    return out


# =============================================================================
# 6. Zstandard (séquences LZ77 + offsets répétés + codage entropique adaptatif)
# =============================================================================
def zstd_compress(data):
    n = len(data)
    toks = lz77_parse(data, 1 << 17, 4, 4096, 32)
    rc = RCEnc()
    lit0 = [1024] * 256
    ll_m = IntModel(1)
    ml_m = IntModel(3)
    oc_m = IntModel(1)
    of_m = IntModel(4)
    reps = [1, 4, 8]
    pend = []
    nseq = 0
    produced = 0

    def put_lit(b):
        m = 1
        for i in range(7, -1, -1):
            bb = (b >> i) & 1
            rc.bit(lit0, m, bb)
            m = (m << 1) | bb

    for t in toks:
        if t.__class__ is int:
            pend.append(t)
            continue
        ln, dist = t
        enc_uint(rc, ll_m, 0, len(pend))
        for b in pend:
            put_lit(b)
        c = min(2, len(pend))
        enc_uint(rc, ml_m, c, ln - 4)
        if dist in reps:
            k = reps.index(dist)
            enc_uint(rc, oc_m, 0, k)
            reps.remove(dist)
            reps.insert(0, dist)
        else:
            enc_uint(rc, oc_m, 0, 3)
            enc_uint(rc, of_m, min(3, (ln - 4) // 4), dist - 1)
            reps = [dist] + reps[:2]
        produced += len(pend) + ln
        pend = []
        nseq += 1
    for b in pend:
        put_lit(b)
    return b'\x28\xb5\x2f\xfd' + struct.pack('<QII', n, nseq, crc32(data)) + rc.finish()


def zstd_decompress(blob):
    if blob[:4] != b'\x28\xb5\x2f\xfd':
        raise ValueError("signature Zstandard absente")
    n, nseq, crc = struct.unpack_from('<QII', blob, 4)
    rd = RCDec(blob, 20)
    lit0 = [1024] * 256
    ll_m = IntModel(1)
    ml_m = IntModel(3)
    oc_m = IntModel(1)
    of_m = IntModel(4)
    reps = [1, 4, 8]
    out = bytearray()

    def get_lit():
        m = 1
        while m < 256:
            m = (m << 1) | rd.bit(lit0, m)
        return m & 0xFF

    for _ in range(nseq):
        ll = dec_uint(rd, ll_m, 0)
        for _k in range(ll):
            out.append(get_lit())
        ln = dec_uint(rd, ml_m, min(2, ll)) + 4
        k = dec_uint(rd, oc_m, 0)
        if k < 3:
            dist = reps[k]
            reps.remove(dist)
            reps.insert(0, dist)
        else:
            dist = dec_uint(rd, of_m, min(3, (ln - 4) // 4)) + 1
            reps = [dist] + reps[:2]
        st = len(out) - dist
        if st < 0:
            raise ValueError("flux Zstandard corrompu")
        if dist >= ln:
            out += out[st:st + ln]
        else:
            for j in range(ln):
                out.append(out[st + j])
    while len(out) < n:
        out.append(get_lit())
    out = bytes(out[:n])
    if crc32(out) != crc:
        raise ValueError("somme de contrôle Zstandard incorrecte")
    return out


LOSSLESS = {
    'Zstandard': (zstd_compress, zstd_decompress),
    'Zlib': (zlib_compress, zlib_decompress),
    'LZip': (lzip_compress, lzip_decompress),
}


def compress_bytes(method, data):
    return LOSSLESS[method][0](bytes(data))


def decompress_bytes(method, blob):
    return LOSSLESS[method][1](blob)


# =============================================================================
# 7. FFT, DCT-IV, MDCT (transformées communes aux codecs audio)
# =============================================================================
def make_fft(n):
    rev = [0] * n
    bits = n.bit_length() - 1
    for i in range(n):
        rev[i] = int(format(i, '0%db' % bits)[::-1], 2) if bits else 0
    tw = [cmath.exp(-2j * math.pi * k / n) for k in range(n // 2)]

    def fft(a):
        a = [a[r] for r in rev]
        size = 2
        while size <= n:
            half = size // 2
            step = n // size
            for i in range(0, n, size):
                for j in range(half):
                    u = a[i + j]
                    v = a[i + j + half] * tw[j * step]
                    a[i + j] = u + v
                    a[i + j + half] = u - v
            size *= 2
        return a
    return fft


class DCT4:
    """DCT-IV orthonormale de longueur N (puissance de 2), calculée par FFT N/2."""
    def __init__(self, N):
        self.N = N
        h = N // 2
        self.fft = make_fft(h)
        self.tw = [cmath.exp(-1j * math.pi * (4 * n + 1) / (4 * N)) for n in range(h)]
        self.tw2 = [cmath.exp(-1j * math.pi * k / N) for k in range(h)]
        self.s = math.sqrt(2.0 / N)

    def __call__(self, x):
        N = self.N
        h = N // 2
        tw = self.tw
        tw2 = self.tw2
        t = [complex(x[2 * n], x[N - 1 - 2 * n]) * tw[n] for n in range(h)]
        T = self.fft(t)
        X = [0.0] * N
        s = self.s
        for k in range(h):
            y = T[k] * tw2[k]
            X[2 * k] = y.real * s
            X[N - 1 - 2 * k] = -y.imag * s
        return X


def sine_window(N):
    return [math.sin(math.pi * (n + 0.5) / (2 * N)) for n in range(2 * N)]


def kbd_window(N, alpha=4.0):
    def i0(x):
        s = 1.0
        t = 1.0
        k = 1
        while True:
            t *= (x / 2.0 / k) ** 2
            s += t
            k += 1
            if t < 1e-12 * s:
                return s
    kais = [i0(math.pi * alpha * math.sqrt(max(0.0, 1 - (2.0 * j / N - 1) ** 2)))
            for j in range(N + 1)]
    tot = sum(kais)
    cum = 0.0
    w = []
    for j in range(N):
        cum += kais[j]
        w.append(math.sqrt(cum / tot))
    return w + w[::-1]


class MDCT:
    def __init__(self, N, window='sine'):
        self.N = N
        self.d = DCT4(N)
        self.w = sine_window(N) if window == 'sine' else kbd_window(N)

    def forward(self, x):                       # x : 2N échantillons
        N = self.N
        h = N // 2
        w = self.w
        xw = [x[i] * w[i] for i in range(2 * N)]
        a = xw[0:h]
        b = xw[h:N]
        c = xw[N:N + h]
        d = xw[N + h:]
        u = [-c[h - 1 - i] - d[i] for i in range(h)] + [a[i] - b[h - 1 - i] for i in range(h)]
        return self.d(u)

    def inverse(self, X):                       # renvoie 2N échantillons fenêtrés
        N = self.N
        h = N // 2
        v = self.d(X)
        u1 = v[:h]
        u2 = v[h:]
        y = (u2 + [-u2[h - 1 - i] for i in range(h)]
             + [-u1[h - 1 - i] for i in range(h)] + [-u1[i] for i in range(h)])
        w = self.w
        return [y[i] * w[i] for i in range(2 * N)]


_MDCT_CACHE = {}


def get_mdct(N, window):
    k = (N, window)
    if k not in _MDCT_CACHE:
        _MDCT_CACHE[k] = MDCT(N, window)
    return _MDCT_CACHE[k]


def mdct_analyze(x, md):
    N = md.N
    L = len(x)
    nb = -(-L // N)
    xp = [0.0] * N + list(x) + [0.0] * (N * (nb + 2) - N - L)
    return [md.forward(xp[f * N:f * N + 2 * N]) for f in range(nb + 1)]


def mdct_synth(frames, md, L):
    N = md.N
    out = [0.0] * (N * (len(frames) + 1))
    for f, X in enumerate(frames):
        y = md.inverse(X)
        b = f * N
        out[b:b + 2 * N] = [o + v for o, v in zip(out[b:b + 2 * N], y)]
    return out[N:N + L]


def band_edges(N):
    e = [0]
    while e[-1] < N:
        e.append(min(N, e[-1] + max(4, e[-1] // 5)))
    return e


def to_pcm16(x):
    return [32767 if v > 32767 else (-32768 if v < -32768 else int(math.floor(v + 0.5))) for v in x]


def audio_step(q):
    """Pas de quantification de base (qualité 1..100)."""
    return 2.0 ** ((100 - q) / 8.0)


def _q(v, st, rnd=0.45):
    return int(v / st + rnd) if v >= 0 else -int(-v / st + rnd)


# =============================================================================
# 8. WMA : MDCT 1024 + facteurs d'échelle par bande + quantification adaptative
# =============================================================================
def wma_encode(chs, q):
    N = 1024
    md = get_mdct(N, 'sine')
    edges = band_edges(N)
    nbands = len(edges) - 1
    d0 = audio_step(q)
    rc = RCEnc()
    nb_m, sf_m, q_m = IntModel(1), IntModel(2), IntModel(6)
    for ch in chs:
        prev_first = 0
        for X in mdct_analyze([float(v) for v in ch], md):
            sfs, qb, last = [], [], 0
            for b in range(nbands):
                seg = X[edges[b]:edges[b + 1]]
                rms = math.sqrt(sum(v * v for v in seg) / len(seg))
                step = d0 * max(1.0, (rms / d0) ** 0.25)
                sf = max(0, int(round(4 * math.log2(step))))
                st = 2.0 ** (sf / 4.0)
                qs = [_q(v, st) for v in seg]
                if any(qs):
                    last = b + 1
                sfs.append(sf)
                qb.append(qs)
            enc_uint(rc, nb_m, 0, last)
            prev = prev_first
            p1 = p2 = 0
            for b in range(last):
                enc_sint(rc, sf_m, 1 if b == 0 else 0, sfs[b] - prev)
                prev = sfs[b]
                if b == 0:
                    prev_first = prev
                for v in qb[b]:
                    enc_sint(rc, q_m, nctx(2 * abs(p1) + abs(p2)), v)
                    p2 = p1
                    p1 = v
    return rc.finish()


def wma_decode(data, nch, L, q):
    N = 1024
    md = get_mdct(N, 'sine')
    edges = band_edges(N)
    nf = -(-L // N) + 1
    rd = RCDec(data, 0)
    nb_m, sf_m, q_m = IntModel(1), IntModel(2), IntModel(6)
    chs = []
    for _ in range(nch):
        prev_first = 0
        frames = []
        for _f in range(nf):
            last = dec_uint(rd, nb_m, 0)
            X = [0.0] * N
            prev = prev_first
            p1 = p2 = 0
            for b in range(last):
                prev += dec_sint(rd, sf_m, 1 if b == 0 else 0)
                if b == 0:
                    prev_first = prev
                st = 2.0 ** (prev / 4.0)
                for k in range(edges[b], edges[b + 1]):
                    v = dec_sint(rd, q_m, nctx(2 * abs(p1) + abs(p2)))
                    X[k] = v * st
                    p2 = p1
                    p1 = v
            frames.append(X)
        chs.append(to_pcm16(mdct_synth(frames, md, L)))
    return chs


# =============================================================================
# 9. E-AC-3 : MDCT 256 (KBD), exposants + mantisses, allocation de bits, mid/side
# =============================================================================
def _eac3_m(e, emax, mbase):
    if e == 0:
        return 0
    return max(0, min(15, int(round(mbase - 0.4 * (emax - e)))))


def eac3_encode(chs, q):
    N = 256
    md = get_mdct(N, 'kbd')
    edges = band_edges(N)
    nbands = len(edges) - 1
    mbase = 2 + q * 0.12
    if len(chs) == 2:
        streams = [[(a + b) * 0.5 for a, b in zip(chs[0], chs[1])],
                   [(a - b) * 0.5 for a, b in zip(chs[0], chs[1])]]
    else:
        streams = [[float(v) for v in c] for c in chs]
    rc = RCEnc()
    e_m = IntModel(2)
    for s in streams:
        for X in mdct_analyze(s, md):
            es = []
            for b in range(nbands):
                mx = max(abs(v) for v in X[edges[b]:edges[b + 1]])
                es.append(0 if mx <= 1.0 else min(30, int(math.ceil(math.log2(mx)))))
            prev = 0
            for b in range(nbands):
                enc_sint(rc, e_m, 1 if b == 0 else 0, es[b] - prev)
                prev = es[b]
            emax = max(es)
            for b in range(nbands):
                m = _eac3_m(es[b], emax, mbase)
                if m == 0:
                    continue
                st = 2.0 ** (es[b] - m)
                lim = 1 << m
                for v in X[edges[b]:edges[b + 1]]:
                    qv = int(math.floor(v / st + 0.5))
                    qv = lim if qv > lim else (-lim if qv < -lim else qv)
                    rc.direct(qv + lim, m + 1)
    return rc.finish()


def eac3_decode(data, nch, L, q):
    N = 256
    md = get_mdct(N, 'kbd')
    edges = band_edges(N)
    nbands = len(edges) - 1
    mbase = 2 + q * 0.12
    nf = -(-L // N) + 1
    rd = RCDec(data, 0)
    e_m = IntModel(2)
    streams = []
    for _ in range(nch):
        frames = []
        for _f in range(nf):
            es = []
            prev = 0
            for b in range(nbands):
                prev += dec_sint(rd, e_m, 1 if b == 0 else 0)
                es.append(prev)
            emax = max(es)
            X = [0.0] * N
            for b in range(nbands):
                m = _eac3_m(es[b], emax, mbase)
                if m == 0:
                    continue
                st = 2.0 ** (es[b] - m)
                lim = 1 << m
                for k in range(edges[b], edges[b + 1]):
                    X[k] = (rd.direct(m + 1) - lim) * st
            frames.append(X)
        streams.append(mdct_synth(frames, md, L))
    if nch == 2:
        m_, s_ = streams
        return [to_pcm16([a + b for a, b in zip(m_, s_)]),
                to_pcm16([a - b for a, b in zip(m_, s_)])]
    return [to_pcm16(s) for s in streams]


# =============================================================================
# 10. DTS : banque de 32 sous-bandes (MDCT 32) + ADPCM par sous-bande
# =============================================================================
DTS_NB = 32      # sous-bandes
DTS_BL = 8       # échantillons de sous-bande par bloc ADPCM


def dts_encode(chs, q):
    md = get_mdct(DTS_NB, 'sine')
    d0 = audio_step(q)
    rc = RCEnc()
    sil_p = [[1024] for _ in range(DTS_NB)]
    sf_m, a_m, q_m = IntModel(1), IntModel(1), IntModel(3)
    for ch in chs:
        frames = mdct_analyze([float(v) for v in ch], md)
        F = len(frames)
        Fp = -(-F // DTS_BL) * DTS_BL
        frames += [[0.0] * DTS_NB] * (Fp - F)
        h1 = [0.0] * DTS_NB
        lastsf = [0] * DTS_NB
        for blk in range(Fp // DTS_BL):
            for k in range(DTS_NB):
                x = [frames[blk * DTS_BL + t][k] for t in range(DTS_BL)]
                mx = max(abs(v) for v in x)
                if mx < 0.5 * d0:
                    rc.bit(sil_p[k], 0, 1)
                    h1[k] = 0.0
                    continue
                rc.bit(sil_p[k], 0, 0)
                rms = math.sqrt(sum(v * v for v in x) / DTS_BL)
                step = d0 * max(1.0, (rms / d0) ** 0.2)
                sf = max(0, int(round(4 * math.log2(step))))
                st = 2.0 ** (sf / 4.0)
                enc_sint(rc, sf_m, 0, sf - lastsf[k])
                lastsf[k] = sf
                # prédicteur d'ordre 1 (coefficient en 1/8)
                num = den = 0.0
                pv = h1[k]
                for v in x:
                    num += v * pv
                    den += pv * pv
                    pv = v
                a = 0
                if den > 1e-9:
                    a = max(-8, min(8, int(round(8.0 * num / den))))
                if a:
                    e1 = e0 = 0.0
                    pv = h1[k]
                    for v in x:
                        e1 += (v - a / 8.0 * pv) ** 2
                        e0 += v * v
                        pv = v
                    if e1 > 0.8 * e0:
                        a = 0
                enc_sint(rc, a_m, 0, a)
                r = h1[k]
                pq = 0
                for v in x:
                    pred = a / 8.0 * r
                    qv = _q(v - pred, st)
                    enc_sint(rc, q_m, min(2, abs(pq)), qv)
                    r = pred + qv * st
                    pq = qv
                h1[k] = r
    return rc.finish()


def dts_decode(data, nch, L, q):
    md = get_mdct(DTS_NB, 'sine')
    F = -(-L // DTS_NB) + 1
    Fp = -(-F // DTS_BL) * DTS_BL
    rd = RCDec(data, 0)
    sil_p = [[1024] for _ in range(DTS_NB)]
    sf_m, a_m, q_m = IntModel(1), IntModel(1), IntModel(3)
    out = []
    for _ in range(nch):
        frames = [[0.0] * DTS_NB for _f in range(Fp)]
        h1 = [0.0] * DTS_NB
        lastsf = [0] * DTS_NB
        for blk in range(Fp // DTS_BL):
            for k in range(DTS_NB):
                if rd.bit(sil_p[k], 0):
                    h1[k] = 0.0
                    continue
                lastsf[k] += dec_sint(rd, sf_m, 0)
                st = 2.0 ** (lastsf[k] / 4.0)
                a = dec_sint(rd, a_m, 0)
                r = h1[k]
                pq = 0
                for t in range(DTS_BL):
                    pred = a / 8.0 * r
                    qv = dec_sint(rd, q_m, min(2, abs(pq)))
                    r = pred + qv * st
                    frames[blk * DTS_BL + t][k] = r
                    pq = qv
                h1[k] = r
        out.append(to_pcm16(mdct_synth(frames[:F], md, L)))
    return out


# =============================================================================
# 11. Images : conversions de couleur
# =============================================================================
def img_qstep(q):
    return max(1.0, 2.0 ** ((100 - q) / 14.0))


def rgb_to_ycc(rgb, w, h):
    r, g, b = rgb[0::3], rgb[1::3], rgb[2::3]
    Y = [0.299 * x + 0.587 * y + 0.114 * z for x, y, z in zip(r, g, b)]
    Cb = [128.0 - 0.168736 * x - 0.331264 * y + 0.5 * z for x, y, z in zip(r, g, b)]
    Cr = [128.0 + 0.5 * x - 0.418688 * y - 0.081312 * z for x, y, z in zip(r, g, b)]
    return ([Y[i * w:(i + 1) * w] for i in range(h)],
            [Cb[i * w:(i + 1) * w] for i in range(h)],
            [Cr[i * w:(i + 1) * w] for i in range(h)])


def ycc_to_rgb(Y, Cb, Cr, w, h):
    out = bytearray(w * h * 3)
    p = 0
    for y in range(h):
        for a, b, c in zip(Y[y], Cb[y], Cr[y]):
            r = a + 1.402 * (c - 128.0)
            g = a - 0.344136 * (b - 128.0) - 0.714136 * (c - 128.0)
            bl = a + 1.772 * (b - 128.0)
            out[p] = 0 if r < 0 else (255 if r > 255 else int(r + 0.5))
            out[p + 1] = 0 if g < 0 else (255 if g > 255 else int(g + 0.5))
            out[p + 2] = 0 if bl < 0 else (255 if bl > 255 else int(bl + 0.5))
            p += 3
    return out


def down2(P, w, h):
    cw, ch = (w + 1) // 2, (h + 1) // 2
    out = []
    for j in range(ch):
        r0 = P[2 * j]
        r1 = P[2 * j + 1] if 2 * j + 1 < h else r0
        if w & 1:
            r0 = r0 + [r0[-1]]
            r1 = r1 + [r1[-1]]
        out.append([(r0[2 * i] + r0[2 * i + 1] + r1[2 * i] + r1[2 * i + 1]) * 0.25
                    for i in range(cw)])
    return out, cw, ch


def up2(P, w, h):
    out = []
    for j in range(h):
        row = P[j // 2]
        out.append([v for v in row for _ in (0, 1)][:w])
    return out


# =============================================================================
# 12. VP8 / AVIF : prédiction intra + DCT + quantification + codage arithmétique
# =============================================================================
def dct_matrix(B):
    return [[(math.sqrt(1.0 / B) if k == 0 else math.sqrt(2.0 / B)) *
             math.cos(math.pi * (2 * n + 1) * k / (2.0 * B)) for n in range(B)] for k in range(B)]


def zigzag(B):
    order = []
    for s in range(2 * B - 1):
        diag = [(i, s - i) for i in range(B) if 0 <= s - i < B]
        if s % 2 == 0:
            diag.reverse()
        order += diag
    return order


_DCT_CACHE = {}


def dct_tools(B):
    if B not in _DCT_CACHE:
        C = dct_matrix(B)
        _DCT_CACHE[B] = (C, [list(c) for c in zip(*C)], zigzag(B))
    return _DCT_CACHE[B]


def fdct(res, C):
    tmp = [[sum(c * v for c, v in zip(Cu, row)) for Cu in C] for row in res]
    cols = list(zip(*tmp))
    return [[sum(c * v for c, v in zip(Cv, col)) for col in cols] for Cv in C]


def idct(T, CT):
    tmp = [[sum(t * c for t, c in zip(Tv, CTx)) for CTx in CT] for Tv in T]
    tcols = list(zip(*tmp))
    return [[sum(c * t for c, t in zip(CTy, colx)) for colx in tcols] for CTy in CT]


def intra_params(method):
    if method == 'VP8':    # 0 DC, 1 V, 2 H, 3 TM
        return dict(B=4, modes=(0, 1, 2, 3), wf=0.0, post=False)
    # AVIF : 4 Paeth, 5 Smooth
    return dict(B=8, modes=(0, 1, 2, 4, 5), wf=1.0, post=True)


def predict(mode, B, top, left, tl, ht, hl):
    if mode == 0:
        vals = (list(top) if ht else []) + (list(left) if hl else [])
        dc = (sum(vals) + len(vals) // 2) // len(vals) if vals else 128
        return [[dc] * B for _ in range(B)]
    if mode == 1:
        return [list(top) for _ in range(B)]
    if mode == 2:
        return [[left[i]] * B for i in range(B)]
    if mode == 3:
        return [[min(255, max(0, left[i] + top[j] - tl)) for j in range(B)] for i in range(B)]
    if mode == 4:
        out = []
        for i in range(B):
            l = left[i]
            row = []
            for j in range(B):
                t = top[j]
                pa, pb, pc = abs(t - tl), abs(l - tl), abs(l + t - 2 * tl)
                row.append(l if (pa <= pb and pa <= pc) else (t if pb <= pc else tl))
            out.append(row)
        return out
    bl, tr = left[B - 1], top[B - 1]
    return [[((B - 1 - i) * top[j] + (i + 1) * bl + (B - 1 - j) * left[i] + (j + 1) * tr + B)
             // (2 * B) for j in range(B)] for i in range(B)]


def neighbors(R, x0, y0, B):
    ht, hl = y0 > 0, x0 > 0
    top = R[y0 - 1][x0:x0 + B] if ht else [128] * B
    left = [R[y0 + i][x0 - 1] for i in range(B)] if hl else [128] * B
    tl = R[y0 - 1][x0 - 1] if (ht and hl) else 128
    return top, left, tl, ht, hl


def step_matrix(B, step, wf):
    d = max(1, 2 * B - 2)
    return [[step * (1.0 + wf * (u + v) / d) for u in range(B)] for v in range(B)]


def recon_block(R, x0, y0, B, pred, Q, S, CT):
    if any(any(r) for r in Q):
        T = [[q * s for q, s in zip(rq, rs)] for rq, rs in zip(Q, S)]
        res = idct(T, CT)
        for i in range(B):
            R[y0 + i][x0:x0 + B] = [
                0 if v < 0 else (255 if v > 255 else v)
                for v in (int(math.floor(p + r + 0.5)) for p, r in zip(pred[i], res[i]))]
    else:
        for i in range(B):
            R[y0 + i][x0:x0 + B] = pred[i]


def new_intra_models():
    return dict(mode=IntModel(6), n=IntModel(3), co=IntModel(18))


def _pos_bucket(i):
    return min(5, (i + 1).bit_length() - 1)


def intra_plane_enc(rc, P, w, h, prm, step, mdl):
    B = prm['B']
    C, CT, zz = dct_tools(B)
    S = step_matrix(B, step, prm['wf'])
    pw, ph = -(-w // B) * B, -(-h // B) * B
    src = [row + [row[-1]] * (pw - w) for row in P]
    src += [src[-1]] * (ph - h)
    R = [[0] * pw for _ in range(ph)]
    pmode, pn = 0, 0
    for by in range(0, ph, B):
        for bx in range(0, pw, B):
            top, left, tl, ht, hl = neighbors(R, bx, by, B)
            orig = [src[by + i][bx:bx + B] for i in range(B)]
            best = None
            for m in prm['modes']:
                pr = predict(m, B, top, left, tl, ht, hl)
                sad = sum(abs(a - b) for ro, rp in zip(orig, pr) for a, b in zip(ro, rp))
                if best is None or sad < best[0]:
                    best = (sad, m, pr)
            _, mode, pred = best
            res = [[a - b for a, b in zip(ro, rp)] for ro, rp in zip(orig, pred)]
            T = fdct(res, C)
            Q = [[_q(T[v][u], S[v][u]) for u in range(B)] for v in range(B)]
            qs = [Q[v][u] for v, u in zz]
            n = 0
            for i in range(len(qs) - 1, -1, -1):
                if qs[i]:
                    n = i + 1
                    break
            enc_uint(rc, mdl['mode'], pmode, mode)
            enc_uint(rc, mdl['n'], 0 if pn == 0 else (1 if pn <= 3 else 2), n)
            pm = 0
            for i in range(n):
                enc_sint(rc, mdl['co'], _pos_bucket(i) * 3 + min(2, pm), qs[i])
                pm = abs(qs[i])
            pmode, pn = mode, n
            recon_block(R, bx, by, B, pred, Q, S, CT)
    return R


def intra_plane_dec(rd, w, h, prm, step, mdl):
    B = prm['B']
    C, CT, zz = dct_tools(B)
    S = step_matrix(B, step, prm['wf'])
    pw, ph = -(-w // B) * B, -(-h // B) * B
    R = [[0] * pw for _ in range(ph)]
    pmode, pn = 0, 0
    for by in range(0, ph, B):
        for bx in range(0, pw, B):
            top, left, tl, ht, hl = neighbors(R, bx, by, B)
            mode = dec_uint(rd, mdl['mode'], pmode)
            n = dec_uint(rd, mdl['n'], 0 if pn == 0 else (1 if pn <= 3 else 2))
            Q = [[0] * B for _ in range(B)]
            pm = 0
            for i in range(n):
                v = dec_sint(rd, mdl['co'], _pos_bucket(i) * 3 + min(2, pm))
                Q[zz[i][0]][zz[i][1]] = v
                pm = abs(v)
            pred = predict(mode, B, top, left, tl, ht, hl)
            recon_block(R, bx, by, B, pred, Q, S, CT)
            pmode, pn = mode, n
    out = [row[:w] for row in R[:h]]
    if prm['post']:
        deblock(out, B, 2.0 * step)
    return out


def deblock(P, B, thr):
    h = len(P)
    w = len(P[0])
    for x in range(B, w, B):
        for y in range(h):
            r = P[y]
            p, q = r[x - 1], r[x]
            d = q - p
            if d and abs(d) < thr:
                a = int(d / 4)
                r[x - 1] = p + a
                r[x] = q - a
    for y in range(B, h, B):
        r0, r1 = P[y - 1], P[y]
        for x in range(w):
            p, q = r0[x], r1[x]
            d = q - p
            if d and abs(d) < thr:
                a = int(d / 4)
                r0[x] = p + a
                r1[x] = q - a


# =============================================================================
# 13. DjVu (IW44) : ondelettes par lifting 5/3 + quantification + codage contextuel
# =============================================================================
def lift_fwd(a):
    n = len(a)
    if n == 1:
        return [a[0]], []
    ne, no = (n + 1) // 2, n // 2
    d = [0.0] * no
    for i in range(no):
        l = a[2 * i]
        r = a[2 * i + 2] if 2 * i + 2 < n else l
        d[i] = a[2 * i + 1] - 0.5 * (l + r)
    s = [0.0] * ne
    for i in range(ne):
        dl = d[i - 1] if i > 0 else d[0]
        dr = d[i] if i < no else d[no - 1]
        s[i] = a[2 * i] + 0.25 * (dl + dr)
    return s, d


def lift_inv(s, d):
    ne, no = len(s), len(d)
    if no == 0:
        return list(s)
    ev = [0.0] * ne
    for i in range(ne):
        dl = d[i - 1] if i > 0 else d[0]
        dr = d[i] if i < no else d[no - 1]
        ev[i] = s[i] - 0.25 * (dl + dr)
    a = [0.0] * (ne + no)
    for i in range(ne):
        a[2 * i] = ev[i]
    for i in range(no):
        l = ev[i]
        r = ev[i + 1] if i + 1 < ne else l
        a[2 * i + 1] = d[i] + 0.5 * (l + r)
    return a


def n_levels(w, h):
    return max(0, min(5, int(math.log2(max(1, min(w, h)))) - 3))


def dwt2(M, w, h, levels, inverse=False):
    sizes = [(w, h)]
    for _ in range(levels):
        w, h = (w + 1) // 2, (h + 1) // 2
        sizes.append((w, h))
    if not inverse:
        for l in range(levels):
            cw, ch = sizes[l]
            for y in range(ch):
                s, d = lift_fwd(M[y][:cw])
                M[y][:cw] = s + d
            for x in range(cw):
                col = [M[y][x] for y in range(ch)]
                s, d = lift_fwd(col)
                col = s + d
                for y in range(ch):
                    M[y][x] = col[y]
    else:
        for l in range(levels - 1, -1, -1):
            cw, ch = sizes[l]
            for x in range(cw):
                col = [M[y][x] for y in range(ch)]
                ne = (ch + 1) // 2
                col = lift_inv(col[:ne], col[ne:])
                for y in range(ch):
                    M[y][x] = col[y]
            ne = (cw + 1) // 2
            for y in range(ch):
                row = M[y][:cw]
                M[y][:cw] = lift_inv(row[:ne], row[ne:])
    return sizes


def subbands(sizes):
    L = len(sizes) - 1
    cw, ch = sizes[L]
    bands = [(0, 0, cw, ch)]
    for l in range(L, 0, -1):
        pw, ph = sizes[l - 1]
        lw, lh = sizes[l]
        bands += [(lw, 0, pw, lh), (0, lh, lw, ph), (lw, lh, pw, ph)]
    return bands


def _wctx(l, u):
    s = abs(l) + abs(u)
    return 0 if s == 0 else (1 if s == 1 else (2 if s <= 3 else (3 if s <= 7 else 4)))


def dwt_plane_enc(rc, P, w, h, step, mdl):
    M = [[v - 128.0 for v in row] for row in P]
    sizes = dwt2(M, w, h, n_levels(w, h))
    for bi, (x0, y0, x1, y1) in enumerate(subbands(sizes)):
        m = mdl[bi]
        prevq = [0] * (x1 - x0)
        for y in range(y0, y1):
            row = M[y]
            curq = [0] * (x1 - x0)
            l = 0
            for x in range(x0, x1):
                qv = _q(row[x], step)
                enc_sint(rc, m, _wctx(l, prevq[x - x0]), qv)
                curq[x - x0] = qv
                l = qv
            prevq = curq


def dwt_plane_dec(rd, w, h, step, mdl):
    lv = n_levels(w, h)
    M = [[0.0] * w for _ in range(h)]
    sizes = [(w, h)]
    cw, chh = w, h
    for _ in range(lv):
        cw, chh = (cw + 1) // 2, (chh + 1) // 2
        sizes.append((cw, chh))
    for bi, (x0, y0, x1, y1) in enumerate(subbands(sizes)):
        m = mdl[bi]
        prevq = [0] * (x1 - x0)
        for y in range(y0, y1):
            row = M[y]
            curq = [0] * (x1 - x0)
            l = 0
            for x in range(x0, x1):
                qv = dec_sint(rd, m, _wctx(l, prevq[x - x0]))
                row[x] = qv * step
                curq[x - x0] = qv
                l = qv
            prevq = curq
    dwt2(M, w, h, lv, inverse=True)
    return [[v + 128.0 for v in row] for row in M]


# =============================================================================
# 14. Compression d'image (API)
# =============================================================================
IMG_MAGIC = {'VP8': b'VP8 ', 'AVIF': b'AVIF', 'DjVu': b'DJVU'}


def img_encode_lossy(method, rgb, w, h, q):
    Y, Cb, Cr = rgb_to_ycc(rgb, w, h)
    Cb2, cw, ch = down2(Cb, w, h)
    Cr2, _, _ = down2(Cr, w, h)
    step = img_qstep(q)
    rc = RCEnc()
    if method == 'DjVu':
        nb = 1 + 3 * n_levels(w, h)
        nbc = 1 + 3 * n_levels(cw, ch)
        ml = [IntModel(5) for _ in range(nb)]
        mc = [IntModel(5) for _ in range(nbc)]
        dwt_plane_enc(rc, Y, w, h, step, ml)
        dwt_plane_enc(rc, Cb2, cw, ch, step * 1.3, mc)
        dwt_plane_enc(rc, Cr2, cw, ch, step * 1.3, mc)
    else:
        prm = intra_params(method)
        ml, mc = new_intra_models(), new_intra_models()
        intra_plane_enc(rc, Y, w, h, prm, step, ml)
        intra_plane_enc(rc, Cb2, cw, ch, prm, step * 1.2, mc)
        intra_plane_enc(rc, Cr2, cw, ch, prm, step * 1.2, mc)
    return IMG_MAGIC[method] + struct.pack('<IIB', w, h, q) + rc.finish()


def img_decode_lossy(method, blob):
    if blob[:4] != IMG_MAGIC[method]:
        raise ValueError("signature %s absente" % method)
    w, h, q = struct.unpack_from('<IIB', blob, 4)
    cw, ch = (w + 1) // 2, (h + 1) // 2
    step = img_qstep(q)
    rd = RCDec(blob, 13)
    if method == 'DjVu':
        ml = [IntModel(5) for _ in range(1 + 3 * n_levels(w, h))]
        mc = [IntModel(5) for _ in range(1 + 3 * n_levels(cw, ch))]
        Y = dwt_plane_dec(rd, w, h, step, ml)
        Cb = dwt_plane_dec(rd, cw, ch, step * 1.3, mc)
        Cr = dwt_plane_dec(rd, cw, ch, step * 1.3, mc)
    else:
        prm = intra_params(method)
        ml, mc = new_intra_models(), new_intra_models()
        Y = intra_plane_dec(rd, w, h, prm, step, ml)
        Cb = intra_plane_dec(rd, cw, ch, prm, step * 1.2, mc)
        Cr = intra_plane_dec(rd, cw, ch, prm, step * 1.2, mc)
    return bytes(ycc_to_rgb(Y, up2(Cb, w, h), up2(Cr, w, h), w, h)), w, h


def img_compress(method, rgb, w, h, q):
    if method in LOSSLESS:
        return b'RIMG' + struct.pack('<II', w, h) + compress_bytes(method, rgb)
    return img_encode_lossy(method, rgb, w, h, q)


def img_decompress(method, blob):
    if method in LOSSLESS:
        if blob[:4] != b'RIMG':
            raise ValueError("signature image absente")
        w, h = struct.unpack_from('<II', blob, 4)
        return decompress_bytes(method, blob[12:]), w, h
    return img_decode_lossy(method, blob)


# =============================================================================
# 15. Métriques image : MSE, PSNR, SSIM
# =============================================================================
def mse_bytes(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b)) / max(1, len(a))


def psnr_from_mse(mse, peak):
    return float('inf') if mse <= 0 else 10.0 * math.log10(peak * peak / mse)


def _luma_rows(rgb, w, h):
    r, g, b = rgb[0::3], rgb[1::3], rgb[2::3]
    Y = [0.299 * x + 0.587 * y + 0.114 * z for x, y, z in zip(r, g, b)]
    return [Y[i * w:(i + 1) * w] for i in range(h)]


def ssim_rgb(a, b, w, h):
    """SSIM moyen sur la luminance (fenêtres uniformes 8x8, pas de 4 pixels)."""
    if a == b:
        return 1.0
    A, Bm = _luma_rows(a, w, h), _luma_rows(b, w, h)
    win = min(8, w, h)
    stride = max(1, win // 2)
    AA = [[v * v for v in r] for r in A]
    BB = [[v * v for v in r] for r in Bm]
    AB = [[x * y for x, y in zip(ra, rb)] for ra, rb in zip(A, Bm)]
    C1, C2 = (0.01 * 255) ** 2, (0.03 * 255) ** 2
    N = float(win * win)
    tot = 0.0
    cnt = 0
    for y in range(0, h - win + 1, stride):
        ra, rb = A[y:y + win], Bm[y:y + win]
        raa, rbb, rab = AA[y:y + win], BB[y:y + win], AB[y:y + win]
        for x in range(0, w - win + 1, stride):
            x2 = x + win
            sa = sum(sum(r[x:x2]) for r in ra)
            sb = sum(sum(r[x:x2]) for r in rb)
            saa = sum(sum(r[x:x2]) for r in raa)
            sbb = sum(sum(r[x:x2]) for r in rbb)
            sab = sum(sum(r[x:x2]) for r in rab)
            ma, mb = sa / N, sb / N
            va, vb = saa / N - ma * ma, sbb / N - mb * mb
            cov = sab / N - ma * mb
            tot += ((2 * ma * mb + C1) * (2 * cov + C2)) / ((ma * ma + mb * mb + C1) * (va + vb + C2))
            cnt += 1
    return tot / cnt if cnt else 1.0


def run_image(method, rgb, w, h, q):
    t0 = time.perf_counter()
    blob = img_compress(method, rgb, w, h, q)
    tc = time.perf_counter() - t0
    t0 = time.perf_counter()
    rgb2, w2, h2 = img_decompress(method, blob)
    td = time.perf_counter() - t0
    mse = mse_bytes(rgb, rgb2)
    return dict(method=method, q=(None if method in LOSSLESS else q), init=len(rgb), final=len(blob),
                mse=mse, psnr=psnr_from_mse(mse, 255.0), ssim=ssim_rgb(rgb, rgb2, w, h),
                tc=tc, td=td, decoded=rgb2, w=w2, h=h2)


# =============================================================================
# 16. Lecture / écriture d'images (PNG, BMP, PPM) sans bibliothèque
# =============================================================================
def load_png(data):
    if data[:8] != b'\x89PNG\r\n\x1a\n':
        raise ValueError("pas un PNG")
    pos = 8
    idat = bytearray()
    plte = None
    w = h = bd = ct = il = 0
    while pos < len(data):
        ln = struct.unpack_from('>I', data, pos)[0]
        typ = data[pos + 4:pos + 8]
        body = data[pos + 8:pos + 8 + ln]
        pos += 12 + ln
        if typ == b'IHDR':
            w, h, bd, ct, _cm, _fm, il = struct.unpack('>IIBBBBB', body)
        elif typ == b'PLTE':
            plte = body
        elif typ == b'IDAT':
            idat += body
        elif typ == b'IEND':
            break
    if bd != 8 or il != 0 or ct not in (0, 2, 3, 4, 6):
        raise ValueError("PNG non pris en charge (8 bits, non entrelacé uniquement)")
    raw, _ = inflate(bytes(idat), 2)
    ch = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[ct]
    stride = w * ch
    bpp = ch
    out = bytearray(h * stride)
    prev = bytearray(stride)
    p = 0
    for y in range(h):
        f = raw[p]
        line = bytearray(raw[p + 1:p + 1 + stride])
        p += 1 + stride
        if f == 1:
            for i in range(bpp, stride):
                line[i] = (line[i] + line[i - bpp]) & 255
        elif f == 2:
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 255
        elif f == 3:
            for i in range(stride):
                a = line[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + ((a + prev[i]) >> 1)) & 255
        elif f == 4:
            for i in range(stride):
                a = line[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                pa, pb, pc = abs(b - c), abs(a - c), abs(a + b - 2 * c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                line[i] = (line[i] + pr) & 255
        out[y * stride:(y + 1) * stride] = line
        prev = line
    rgb = bytearray(w * h * 3)
    if ct == 2:
        rgb = out
    elif ct == 6:
        rgb[0::3], rgb[1::3], rgb[2::3] = out[0::4], out[1::4], out[2::4]
    elif ct == 0:
        rgb[0::3], rgb[1::3], rgb[2::3] = out, out, out
    elif ct == 4:
        g = out[0::2]
        rgb[0::3], rgb[1::3], rgb[2::3] = g, g, g
    else:
        pal = [plte[i:i + 3] for i in range(0, len(plte), 3)]
        for i, v in enumerate(out):
            rgb[3 * i:3 * i + 3] = pal[v]
    return bytes(rgb), w, h


def load_bmp(data):
    if data[:2] != b'BM':
        raise ValueError("pas un BMP")
    off = struct.unpack_from('<I', data, 10)[0]
    w, h = struct.unpack_from('<ii', data, 18)
    _pl, bpp, comp = struct.unpack_from('<HHI', data, 26)
    if comp not in (0, 3) or bpp not in (24, 32):
        raise ValueError("BMP non pris en charge (24/32 bits non compressé uniquement)")
    flip = h > 0
    h = abs(h)
    bpx = bpp // 8
    stride = ((w * bpp + 31) // 32) * 4
    out = bytearray(w * h * 3)
    for y in range(h):
        sy = h - 1 - y if flip else y
        row = data[off + sy * stride: off + sy * stride + w * bpx]
        o = y * w * 3
        out[o:o + w * 3:3] = row[2::bpx]
        out[o + 1:o + w * 3:3] = row[1::bpx]
        out[o + 2:o + w * 3:3] = row[0::bpx]
    return bytes(out), w, h


def load_ppm(data):
    if data[:2] not in (b'P6', b'P5'):
        raise ValueError("PPM/PGM binaire (P6/P5) uniquement")
    kind = data[:2]
    toks = []
    i = 2
    while len(toks) < 3:
        while data[i:i + 1].isspace():
            i += 1
        if data[i:i + 1] == b'#':
            while data[i:i + 1] != b'\n':
                i += 1
            continue
        j = i
        while not data[j:j + 1].isspace():
            j += 1
        toks.append(int(data[i:j]))
        i = j
    i += 1
    w, h, mx = toks
    if mx != 255:
        raise ValueError("PPM : profondeur 255 uniquement")
    if kind == b'P6':
        return bytes(data[i:i + w * h * 3]), w, h
    g = data[i:i + w * h]
    out = bytearray(w * h * 3)
    out[0::3], out[1::3], out[2::3] = g, g, g
    return bytes(out), w, h


def _load_pillow(path):
    im = PILImage.open(path)
    if 'A' in im.getbands() or (im.mode == 'P' and 'transparency' in im.info):
        im = im.convert('RGBA')
        bg = PILImage.new('RGBA', im.size, (255, 255, 255, 255))
        im = PILImage.alpha_composite(bg, im)
    im = im.convert('RGB')
    return im.tobytes(), im.width, im.height


def _load_ffmpeg_image(path):
    cmd = [_ffmpeg_path(), "-v", "error", "-i", path, "-frames:v", "1", "-f", "image2pipe",
           "-vcodec", "ppm", "-pix_fmt", "rgb24", "pipe:1"]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode or not proc.stdout:
        raise RuntimeError(proc.stderr.decode("utf-8", errors="replace") or "Décodage impossible")
    return load_ppm(proc.stdout)


def load_image(path):
    """PNG/BMP/PPM : décodeurs maison. Tous les autres formats (JPEG, GIF, WebP, TIFF,
    PNG 16 bits ou entrelacé...) : Pillow s'il est installé, sinon FFmpeg."""
    with open(path, 'rb') as f:
        data = f.read()
    errs = []
    try:
        if data[:8] == b'\x89PNG\r\n\x1a\n':
            return load_png(data)
        if data[:2] == b'BM':
            return load_bmp(data)
        if data[:2] in (b'P6', b'P5'):
            return load_ppm(data)
    except Exception as e:
        errs.append(str(e))
    if PILImage is not None:
        try:
            return _load_pillow(path)
        except Exception as e:
            errs.append("Pillow : %s" % e)
    try:
        return _load_ffmpeg_image(path)
    except Exception as e:
        errs.append("FFmpeg : %s" % e)
    raise ValueError("Impossible de lire cette image.\n" + "\n".join(errs) +
                     "\nInstallez FFmpeg (dans le PATH) ou Pillow (pip install pillow).")


def save_png(path, rgb, w, h):
    raw = bytearray()
    stride = w * 3
    for y in range(h):
        raw.append(0)
        raw += rgb[y * stride:(y + 1) * stride]

    def chunk(t, b):
        return struct.pack('>I', len(b)) + t + b + struct.pack('>I', crc32(t + b))
    with open(path, 'wb') as f:
        f.write(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', w, h, 8, 2, 0, 0, 0))
                + chunk(b'IDAT', zlib_store(bytes(raw))) + chunk(b'IEND', b''))


def shrink(rgb, w, h, maxside):
    """Réduction par moyenne de blocs si le plus grand côté dépasse maxside."""
    f = -(-max(w, h) // maxside)
    if f <= 1:
        return rgb, w, h
    nw, nh = w // f, h // f
    out = bytearray(nw * nh * 3)
    for c in range(3):
        plane = rgb[c::3]
        for y in range(nh):
            acc = [0] * nw
            for dy in range(f):
                base = (y * f + dy) * w
                row = plane[base:base + nw * f]
                for dx in range(f):
                    acc = [a + b for a, b in zip(acc, row[dx::f])]
            out[(y * nw) * 3 + c:(y * nw + nw) * 3:3] = bytes(a // (f * f) for a in acc)
    return bytes(out), nw, nh


# =============================================================================
# 17. Audio : WAV, compression, métriques MSE / MAE / PSNR
# =============================================================================
AUD_CODECS = {'WMA': (wma_encode, wma_decode, b'WMA2'),
              'E-AC-3': (eac3_encode, eac3_decode, b'EAC3'),
              'DTS': (dts_encode, dts_decode, b'DTS ')}


def load_wav(path, max_seconds=0):
    with wave.open(path, 'rb') as wf:
        nch, sw, rate, nf = wf.getnchannels(), wf.getsampwidth(), wf.getframerate(), wf.getnframes()
        if sw != 2:
            raise ValueError("WAV PCM 16 bits uniquement")
        if max_seconds and nf > int(max_seconds * rate):
            nf = int(max_seconds * rate)
        raw = wf.readframes(nf)
    return _split_pcm(raw, nch), rate


def _split_pcm(raw, nch):
    """octets PCM 16 bits little-endian entrelacés -> liste de tableaux (un par canal)."""
    n = len(raw) // (2 * nch)
    a = array('h')
    a.frombytes(bytes(raw[:n * nch * 2]))
    if sys.byteorder == 'big':
        a.byteswap()
    return [a[c::nch] for c in range(nch)]


def _interleave(chs):
    """liste de canaux -> octets PCM 16 bits little-endian entrelacés."""
    nch, n = len(chs), len(chs[0])
    inter = array('h', bytes(2 * n * nch))
    for c in range(nch):
        inter[c::nch] = chs[c] if isinstance(chs[c], array) else array('h', chs[c])
    if sys.byteorder == 'big':
        inter.byteswap()
    return inter.tobytes()


def save_wav(path, chs, rate):
    with wave.open(path, 'wb') as wf:
        wf.setnchannels(len(chs))
        wf.setsampwidth(2)
        wf.setframerate(rate)
        wf.writeframes(_interleave(chs))


def load_audio(path, max_seconds=0):
    """WAV : lecture directe ; MP3 et autres : décodage via FFmpeg."""
    if path.lower().endswith('.wav'):
        try:
            return load_wav(path, max_seconds)
        except Exception:
            pass
    return load_mp3(path, max_seconds)


def _ffmpeg_path():
    """Retourne ffmpeg ou signale clairement qu'il doit être installé."""
    exe = shutil.which("ffmpeg")
    if not exe:
        raise RuntimeError("FFmpeg est requis pour lire ou enregistrer du MP3. Installez FFmpeg et ajoutez-le au PATH.")
    return exe


def load_mp3(path, max_seconds=0):
    """Décode un MP3 en PCM 16 bits via FFmpeg pour le moteur audio."""
    cmd = [_ffmpeg_path(), "-v", "error", "-i", path]
    if max_seconds:
        cmd += ["-t", str(max_seconds)]
    cmd += ["-f", "s16le", "-acodec", "pcm_s16le", "-ar", "44100", "-ac", "2", "pipe:1"]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode("utf-8", errors="replace") or "Échec du décodage MP3")
    raw = proc.stdout
    if len(raw) < 4:
        raise ValueError("Fichier MP3 vide ou illisible")
    return _split_pcm(raw, 2), 44100


def save_mp3(path, chs, rate, bitrate="192k"):
    """Encode les échantillons PCM en MP3 avec FFmpeg/libmp3lame."""
    nch = len(chs)
    n = len(chs[0]) if chs else 0
    if not n:
        raise ValueError("Aucun échantillon audio à enregistrer")
    raw = _interleave(chs)
    cmd = [_ffmpeg_path(), "-y", "-v", "error", "-f", "s16le", "-ar", str(rate),
           "-ac", str(nch), "-i", "pipe:0", "-codec:a", "libmp3lame", "-b:a", bitrate, path]
    proc = subprocess.run(cmd, input=raw, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode("utf-8", errors="replace") or "Échec de l'encodage MP3")


def aud_compress(method, chs, rate, q):
    nch, n = len(chs), len(chs[0])
    if method in LOSSLESS:
        raw = _interleave(chs)
        return b'RAUD' + struct.pack('<BII', nch, rate, n) + compress_bytes(method, raw)
    enc, _dec, magic = AUD_CODECS[method]
    return magic + struct.pack('<BIIB', nch, rate, n, q) + enc(chs, q)


def aud_decompress(method, blob):
    if method in LOSSLESS:
        if blob[:4] != b'RAUD':
            raise ValueError("signature audio absente")
        nch, rate, n = struct.unpack_from('<BII', blob, 4)
        raw = decompress_bytes(method, blob[13:])
        return _split_pcm(raw, nch), rate
    _enc, dec, magic = AUD_CODECS[method]
    if blob[:4] != magic:
        raise ValueError("signature %s absente" % method)
    nch, rate, n, q = struct.unpack_from('<BIIB', blob, 4)
    return [array('h', c) for c in dec(blob[14:], nch, n, q)], rate


def audio_metrics(a, b):
    tot = sum(len(c) for c in a)
    se = sum((x - y) ** 2 for ca, cb in zip(a, b) for x, y in zip(ca, cb))
    ae = sum(abs(x - y) for ca, cb in zip(a, b) for x, y in zip(ca, cb))
    mse = se / max(1, tot)
    return mse, ae / max(1, tot), psnr_from_mse(mse, 32767.0)


def run_audio(method, chs, rate, q):
    t0 = time.perf_counter()
    blob = aud_compress(method, chs, rate, q)
    tc = time.perf_counter() - t0
    t0 = time.perf_counter()
    out, rate2 = aud_decompress(method, blob)
    td = time.perf_counter() - t0
    mse, mae, psnr = audio_metrics(chs, out)
    return dict(method=method, q=(None if method in LOSSLESS else q),
                init=sum(len(c) for c in chs) * 2, final=len(blob),
                mse=mse, mae=mae, psnr=psnr, tc=tc, td=td, decoded=out, rate=rate2)


def run_text(method, data):
    t0 = time.perf_counter()
    blob = compress_bytes(method, data)
    tc = time.perf_counter() - t0
    t0 = time.perf_counter()
    back = decompress_bytes(method, blob)
    td = time.perf_counter() - t0
    return dict(method=method, init=len(data), final=len(blob), tc=tc, td=td,
                ok=(back == data), decoded=back)


def compress_text(method, data):
    t0 = time.perf_counter()
    blob = compress_bytes(method, data)
    return dict(method=method, blob=blob, init=len(data), final=len(blob),
                tc=time.perf_counter() - t0, q=None)


def decompress_text(st, data):
    t0 = time.perf_counter()
    back = decompress_bytes(st['method'], st['blob'])
    return dict(decoded=back, td=time.perf_counter() - t0, ok=(back == data))


def compress_image(method, rgb, w, h, q):
    t0 = time.perf_counter()
    blob = img_compress(method, rgb, w, h, q)
    return dict(method=method, blob=blob, init=len(rgb), final=len(blob), w=w, h=h,
                q=(None if method in LOSSLESS else q), tc=time.perf_counter() - t0)


def decompress_image(st, rgb):
    t0 = time.perf_counter()
    rgb2, w2, h2 = img_decompress(st['method'], st['blob'])
    td = time.perf_counter() - t0
    mse = mse_bytes(rgb, rgb2)
    return dict(decoded=rgb2, w=w2, h=h2, td=td, mse=mse, psnr=psnr_from_mse(mse, 255.0),
                ssim=ssim_rgb(rgb, rgb2, w2, h2))


def compress_audio(method, chs, rate, q):
    t0 = time.perf_counter()
    blob = aud_compress(method, chs, rate, q)
    return dict(method=method, blob=blob, init=sum(len(c) for c in chs) * 2, final=len(blob),
                q=(None if method in LOSSLESS else q), tc=time.perf_counter() - t0)


def decompress_audio(st, chs):
    t0 = time.perf_counter()
    out, rate2 = aud_decompress(st['method'], st['blob'])
    td = time.perf_counter() - t0
    mse, mae, psnr = audio_metrics(chs, out)
    return dict(decoded=out, rate=rate2, td=td, mse=mse, mae=mae, psnr=psnr)


TEXT_METHODS = ['Zstandard', 'Zlib', 'LZip']
IMG_METHODS = TEXT_METHODS + ['AVIF', 'DjVu', 'VP8']
AUD_METHODS = TEXT_METHODS + ['WMA', 'DTS', 'E-AC-3']


# =============================================================================
# 18. Interface graphique (Tkinter)
# =============================================================================
def fmt_size(n):
    return "%d o" % n if n < 1024 else "%d o (%.1f Ko)" % (n, n / 1024.0)


def fmt_num(x, d=4):
    return "∞ (sans perte)" if x == float('inf') else ("%.*f" % (d, x))


def fmt_t(x):
    return "%.3f" % x


class BaseTab(ttk.Frame):
    def __init__(self, master, app):
        super().__init__(master)
        self.app = app

    def make_tree(self, cols, widths, height=7):
        fr = ttk.Frame(self)
        fr.pack(fill='both', expand=False, padx=8, pady=(4, 8))
        tree = ttk.Treeview(fr, columns=cols, show='headings', height=height)
        for c, wd in zip(cols, widths):
            tree.heading(c, text=c)
            tree.column(c, width=wd, anchor='center')
        sb = ttk.Scrollbar(fr, orient='vertical', command=tree.yview)
        tree.configure(yscrollcommand=sb.set)
        tree.pack(side='left', fill='both', expand=True)
        sb.pack(side='right', fill='y')
        return tree

    def method_box(self, parent, methods):
        ttk.Label(parent, text="  Méthode :").pack(side='left')
        var = tk.StringVar(value=methods[0])
        ttk.Combobox(parent, textvariable=var, values=methods, state='readonly',
                     width=11).pack(side='left')
        return var


# ----------------------------------------------------------------------------- Texte
class TextTab(BaseTab):
    COLS = ('Méthode', 'Taille initiale', 'Taille finale', 'Ratio', 'T. compression (s)',
            'T. décompression (s)', 'Intégrité')

    def __init__(self, master, app):
        super().__init__(master, app)
        self.cur = None
        self.dec = None
        top = ttk.Frame(self)
        top.pack(fill='x', padx=8, pady=6)
        ttk.Button(top, text="Ouvrir un fichier texte…", command=self.open).pack(side='left')
        self.method = self.method_box(top, TEXT_METHODS)
        ttk.Button(top, text="Compresser", command=self.compress).pack(side='left', padx=(8, 2))
        ttk.Button(top, text="Décompresser", command=self.decompress).pack(side='left', padx=2)
        ttk.Button(top, text="Tout comparer", command=self.run_all).pack(side='left', padx=6)
        top2 = ttk.Frame(self)
        top2.pack(fill='x', padx=8)
        ttk.Button(top2, text="Enregistrer le compressé…", command=self.save_blob).pack(side='left')
        ttk.Button(top2, text="Enregistrer le décompressé…", command=self.save).pack(side='left', padx=6)

        body = ttk.Frame(self)
        body.pack(fill='both', expand=True, padx=8, pady=4)
        self.out_title = tk.StringVar(value="Résultat")
        for title, attr in (("Texte original (modifiable)", 'inp'), (None, 'out')):
            col = ttk.Frame(body)
            col.pack(side='left', fill='both', expand=True, padx=4)
            if title:
                ttk.Label(col, text=title).pack(anchor='w')
            else:
                ttk.Label(col, textvariable=self.out_title).pack(anchor='w')
            t = tk.Text(col, height=12, wrap='word', undo=True)
            sb = ttk.Scrollbar(col, command=t.yview)
            t.configure(yscrollcommand=sb.set)
            sb.pack(side='right', fill='y')
            t.pack(fill='both', expand=True)
            setattr(self, attr, t)
        self.tree = self.make_tree(self.COLS, (100, 130, 130, 70, 120, 130, 80))

    def open(self):
        p = filedialog.askopenfilename(filetypes=[("Texte", "*.txt *.csv *.log *.md *.py *.json *.xml *.html"),
                                                  ("Tous les fichiers", "*.*")])
        if not p:
            return
        with open(p, 'rb') as f:
            data = f.read()
        self.inp.delete('1.0', 'end')
        self.inp.insert('1.0', data.decode('utf-8', errors='replace'))

    def data(self):
        return self.inp.get('1.0', 'end-1c').encode('utf-8')

    def _vals(self, st, r=None):
        ratio = st['init'] / st['final'] if st['final'] else 0
        return (st['method'], fmt_size(st['init']), fmt_size(st['final']), "%.2f" % ratio, fmt_t(st['tc']),
                fmt_t(r['td']) if r else '—', ('OK' if r['ok'] else 'ERREUR') if r else '—')

    # --- compression
    def compress(self):
        d = self.data()
        if not d:
            messagebox.showinfo("Texte", "Saisissez ou ouvrez d'abord un texte.")
            return
        m = self.method.get()
        self.app.run_jobs([lambda: dict(compress_text(m, d), orig=d)], self.on_compressed,
                          "Compression du texte…")

    def on_compressed(self, st):
        self.cur, self.dec = st, None
        st['iid'] = self.tree.insert('', 'end', values=self._vals(st))
        ratio = st['init'] / st['final'] if st['final'] else 0
        self.out_title.set("Résultat de la compression (%s)" % st['method'])
        self.out.delete('1.0', 'end')
        self.out.insert('1.0', "Taille initiale : %s\nTaille compressée : %s\nRatio : %.2f\n"
                        "Temps de compression : %s s\n\nDébut du flux compressé (hexadécimal) :\n%s\n\n"
                        "→ Cliquez sur « Décompresser »." % (
                            fmt_size(st['init']), fmt_size(st['final']), ratio, fmt_t(st['tc']),
                            st['blob'][:160].hex(' ')))

    # --- décompression
    def decompress(self):
        st = self.cur
        if not st:
            messagebox.showinfo("Texte", "Compressez d'abord le texte.")
            return
        self.app.run_jobs([lambda: decompress_text(st, st['orig'])],
                          lambda r: self.on_decompressed(st, r), "Décompression du texte…")

    def on_decompressed(self, st, r):
        self.dec = r
        self.tree.item(st['iid'], values=self._vals(st, r))
        self.out_title.set("Texte après décompression (%s) — intégrité : %s" % (
            st['method'], "OK" if r['ok'] else "ERREUR"))
        self.out.delete('1.0', 'end')
        self.out.insert('1.0', r['decoded'].decode('utf-8', errors='replace'))

    # --- comparaison complète
    def run_all(self):
        d = self.data()
        if not d:
            messagebox.showinfo("Texte", "Saisissez ou ouvrez d'abord un texte.")
            return

        def job(m):
            st = compress_text(m, d)
            return st, decompress_text(st, d)

        def show(res):
            st, r = res
            self.tree.insert('', 'end', values=self._vals(st, r))
        self.app.run_jobs([(lambda m=m: job(m)) for m in TEXT_METHODS], show, "Comparaison des méthodes…")

    def save_blob(self):
        if not self.cur:
            return
        p = filedialog.asksaveasfilename(defaultextension=".bin")
        if p:
            with open(p, 'wb') as f:
                f.write(self.cur['blob'])

    def save(self):
        if not self.dec:
            return
        p = filedialog.asksaveasfilename(defaultextension=".txt")
        if p:
            with open(p, 'wb') as f:
                f.write(self.dec['decoded'])


# ----------------------------------------------------------------------------- Image
class ImageTab(BaseTab):
    COLS = ('Méthode', 'Qualité', 'Taille initiale', 'Taille finale', 'Ratio', 'MSE', 'PSNR (dB)',
            'SSIM', 'T. compr. (s)', 'T. décompr. (s)')

    def __init__(self, master, app):
        super().__init__(master, app)
        self.rgb = None
        self.w = self.h = 0
        self.cur = None
        self.dec = None
        self.ph_o = self.ph_d = None
        top = ttk.Frame(self)
        top.pack(fill='x', padx=8, pady=6)
        ttk.Button(top, text="Ouvrir une image…", command=self.open).pack(side='left')
        ttk.Label(top, text="  Côté max (px) :").pack(side='left')
        self.maxside = tk.IntVar(value=256)
        ttk.Spinbox(top, from_=32, to=2048, increment=32, textvariable=self.maxside, width=6).pack(side='left')
        self.method = self.method_box(top, IMG_METHODS)
        ttk.Label(top, text="  Qualité :").pack(side='left')
        self.q = tk.IntVar(value=60)
        ttk.Scale(top, from_=1, to=100, variable=self.q, orient='horizontal', length=140,
                  command=lambda v: self.q.set(int(float(v)))).pack(side='left')
        ttk.Label(top, textvariable=self.q, width=4).pack(side='left')
        top2 = ttk.Frame(self)
        top2.pack(fill='x', padx=8)
        ttk.Button(top2, text="Compresser", command=self.compress).pack(side='left')
        ttk.Button(top2, text="Décompresser", command=self.decompress).pack(side='left', padx=4)
        ttk.Button(top2, text="Tout comparer", command=self.run_all).pack(side='left', padx=4)
        ttk.Button(top2, text="Enregistrer le décompressé (PNG)…", command=self.save).pack(side='right')
        ttk.Button(top2, text="Enregistrer le compressé…", command=self.save_blob).pack(side='right', padx=4)
        ttk.Label(self, text="La qualité ne s'applique qu'à AVIF, DjVu et VP8 (avec perte). "
                             "Zstandard, Zlib et LZip sont sans perte.",
                  foreground='#555').pack(anchor='w', padx=10)

        view = ttk.Frame(self)
        view.pack(fill='both', expand=True, padx=8, pady=4)
        self.lab_o = ttk.Label(view, text="Image originale", anchor='center', relief='groove')
        self.lab_d = ttk.Label(view, text="Résultat", anchor='center', relief='groove', justify='center')
        self.lab_o.pack(side='left', fill='both', expand=True, padx=4)
        self.lab_d.pack(side='left', fill='both', expand=True, padx=4)
        self.tree = self.make_tree(self.COLS, (80, 60, 120, 120, 60, 80, 110, 70, 90, 100), height=6)

    @staticmethod
    def photo(rgb, w, h, box=300):
        ph = tk.PhotoImage(data=b'P6\n%d %d\n255\n' % (w, h) + bytes(rgb))
        f = -(-max(w, h) // box)
        return ph.subsample(f) if f > 1 else ph

    def open(self):
        p = filedialog.askopenfilename(filetypes=[("Toutes les images", "*.png *.jpg *.jpeg *.jpe *.jfif *.gif *.bmp *.webp *.tif *.tiff *.ppm *.pgm *.pbm *.avif *.heic *.ico *.tga"), ("Tous", "*.*")])
        if not p:
            return
        try:
            rgb, w, h = load_image(p)
            rgb, w, h = shrink(rgb, w, h, max(16, self.maxside.get()))
        except Exception as e:
            messagebox.showerror("Image", str(e))
            return
        self.rgb, self.w, self.h = rgb, w, h
        self.cur = self.dec = None
        self.ph_o = self.photo(rgb, w, h)
        self.lab_o.configure(image=self.ph_o, text="")
        self.lab_d.configure(image='', text="Résultat")
        self.app.status.set("Image chargée : %d × %d px (%d o bruts)" % (w, h, len(rgb)))

    def _vals(self, st, r=None):
        ratio = st['init'] / st['final'] if st['final'] else 0
        return (st['method'], '—' if st['q'] is None else st['q'], fmt_size(st['init']),
                fmt_size(st['final']), "%.2f" % ratio,
                fmt_num(r['mse'], 3) if r else '—', fmt_num(r['psnr'], 2) if r else '—',
                "%.4f" % r['ssim'] if r else '—', fmt_t(st['tc']), fmt_t(r['td']) if r else '—')

    def compress(self):
        if self.rgb is None:
            messagebox.showinfo("Image", "Ouvrez d'abord une image.")
            return
        rgb, w, h, q, m = self.rgb, self.w, self.h, self.q.get(), self.method.get()
        self.app.run_jobs([lambda: compress_image(m, rgb, w, h, q)], self.on_compressed,
                          "Compression de l'image…")

    def on_compressed(self, st):
        self.cur, self.dec = st, None
        st['iid'] = self.tree.insert('', 'end', values=self._vals(st))
        ratio = st['init'] / st['final'] if st['final'] else 0
        self.ph_d = None
        self.lab_d.configure(image='', text="Image compressée (%s)\n\nTaille initiale : %s\n"
                             "Taille compressée : %s\nRatio : %.2f\nTemps : %s s\n\n"
                             "→ Cliquez sur « Décompresser »." % (
                                 st['method'], fmt_size(st['init']), fmt_size(st['final']), ratio,
                                 fmt_t(st['tc'])))

    def decompress(self):
        st = self.cur
        if not st:
            messagebox.showinfo("Image", "Compressez d'abord l'image.")
            return
        rgb = self.rgb
        self.app.run_jobs([lambda: decompress_image(st, rgb)], lambda r: self.on_decompressed(st, r),
                          "Décompression de l'image…")

    def on_decompressed(self, st, r):
        self.dec = r
        self.tree.item(st['iid'], values=self._vals(st, r))
        self.ph_d = self.photo(r['decoded'], r['w'], r['h'])
        self.lab_d.configure(image=self.ph_d, text="")

    def run_all(self):
        if self.rgb is None:
            messagebox.showinfo("Image", "Ouvrez d'abord une image.")
            return
        rgb, w, h, q = self.rgb, self.w, self.h, self.q.get()

        def job(m):
            st = compress_image(m, rgb, w, h, q)
            return st, decompress_image(st, rgb)

        def show(res):
            st, r = res
            self.tree.insert('', 'end', values=self._vals(st, r))
            self.dec = r
            self.ph_d = self.photo(r['decoded'], r['w'], r['h'])
            self.lab_d.configure(image=self.ph_d, text="")
        self.app.run_jobs([(lambda m=m: job(m)) for m in IMG_METHODS], show, "Comparaison des méthodes…")

    def save_blob(self):
        if not self.cur:
            return
        p = filedialog.asksaveasfilename(defaultextension=".bin")
        if p:
            with open(p, 'wb') as f:
                f.write(self.cur['blob'])

    def save(self):
        if not self.dec:
            return
        p = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG", "*.png")])
        if p:
            save_png(p, self.dec['decoded'], self.dec['w'], self.dec['h'])


# ----------------------------------------------------------------------------- Audio
class AudioTab(BaseTab):
    COLS = ('Méthode', 'Qualité', 'Taille initiale', 'Taille finale', 'Ratio', 'MSE', 'MAE',
            'PSNR (dB)', 'T. compr. (s)', 'T. décompr. (s)')

    def __init__(self, master, app):
        super().__init__(master, app)
        self.chs = None
        self.rate = 0
        self.cur = None
        self.dec = None
        top = ttk.Frame(self)
        top.pack(fill='x', padx=8, pady=6)
        ttk.Button(top, text="Ouvrir un fichier MP3…", command=self.open).pack(side='left')
        ttk.Label(top, text="  Durée max (s, 0 = tout) :").pack(side='left')
        self.maxsec = tk.IntVar(value=0)
        ttk.Spinbox(top, from_=0, to=600, increment=5, textvariable=self.maxsec, width=5).pack(side='left')
        self.method = self.method_box(top, AUD_METHODS)
        ttk.Label(top, text="  Qualité :").pack(side='left')
        self.q = tk.IntVar(value=60)
        ttk.Scale(top, from_=1, to=100, variable=self.q, orient='horizontal', length=140,
                  command=lambda v: self.q.set(int(float(v)))).pack(side='left')
        ttk.Label(top, textvariable=self.q, width=4).pack(side='left')
        top2 = ttk.Frame(self)
        top2.pack(fill='x', padx=8)
        ttk.Button(top2, text="Compresser", command=self.compress).pack(side='left')
        ttk.Button(top2, text="Décompresser", command=self.decompress).pack(side='left', padx=4)
        ttk.Button(top2, text="Tout comparer", command=self.run_all).pack(side='left', padx=4)
        ttk.Button(top2, text="▶ Original", command=lambda: self.play('orig')).pack(side='left', padx=2)
        ttk.Button(top2, text="▶ Décompressé", command=lambda: self.play('dec')).pack(side='left', padx=2)
        ttk.Button(top2, text="■ Stop", command=self.stop).pack(side='left', padx=2)
        ttk.Button(top2, text="Enregistrer le MP3 décompressé…", command=self.save).pack(side='right')
        ttk.Button(top2, text="Enregistrer le compressé…", command=self.save_blob).pack(side='right', padx=4)
        ttk.Label(self, text="La qualité ne s'applique qu'à WMA, DTS et E-AC-3 (avec perte). "
                             "Zstandard, Zlib et LZip sont sans perte.",
                  foreground='#555').pack(anchor='w', padx=10)
        self.cv_o = self._canvas("Forme d'onde originale")
        self.cv_d = self._canvas("Résultat (compression, puis forme d'onde après décompression)")
        self.tree = self.make_tree(self.COLS, (80, 60, 120, 120, 60, 90, 80, 110, 90, 100), height=6)

    def _canvas(self, title):
        ttk.Label(self, text=title).pack(anchor='w', padx=10)
        cv = tk.Canvas(self, height=90, bg='white', highlightthickness=1, highlightbackground='#aaa')
        cv.pack(fill='x', padx=8, pady=(0, 4))
        return cv

    @staticmethod
    def draw(cv, samples, color):
        cv.delete('all')
        cv.update_idletasks()
        W, H = max(200, cv.winfo_width()), int(cv['height'])
        mid = H // 2
        cv.create_line(0, mid, W, mid, fill='#ccc')
        n = len(samples)
        if n == 0:
            return
        for x in range(W):
            seg = samples[x * n // W:max(x * n // W + 1, (x + 1) * n // W)]
            lo, hi = min(seg), max(seg)
            cv.create_line(x, mid - hi * (mid - 2) / 32768.0, x, mid - lo * (mid - 2) / 32768.0 + 1, fill=color)

    def open(self):
        p = filedialog.askopenfilename(filetypes=[("Audio", "*.mp3 *.wav *.flac *.ogg *.m4a *.aac *.wma"), ("Tous", "*.*")])
        if not p:
            return
        try:
            self.chs, self.rate = load_audio(p, self.maxsec.get())
        except Exception as e:
            messagebox.showerror("Audio", str(e))
            return
        self.cur = self.dec = None
        self.draw(self.cv_o, self.chs[0], '#1f6feb')
        self.cv_d.delete('all')
        dur = len(self.chs[0]) / float(self.rate)
        self.app.status.set("Audio chargé en entier : %d canal(aux), %d Hz, %.1f s%s" % (
            len(self.chs), self.rate, dur,
            " — fichier long : la compression peut prendre plusieurs minutes" if dur > 60 else ""))

    def _vals(self, st, r=None):
        ratio = st['init'] / st['final'] if st['final'] else 0
        return (st['method'], '—' if st['q'] is None else st['q'], fmt_size(st['init']),
                fmt_size(st['final']), "%.2f" % ratio,
                fmt_num(r['mse'], 3) if r else '—', fmt_num(r['mae'], 3) if r else '—',
                fmt_num(r['psnr'], 2) if r else '—', fmt_t(st['tc']), fmt_t(r['td']) if r else '—')

    def compress(self):
        if self.chs is None:
            messagebox.showinfo("Audio", "Ouvrez d'abord un fichier MP3.")
            return
        chs, rate, q, m = self.chs, self.rate, self.q.get(), self.method.get()
        self.app.run_jobs([lambda: compress_audio(m, chs, rate, q)], self.on_compressed,
                          "Compression de l'audio (peut prendre du temps)…")

    def on_compressed(self, st):
        self.cur, self.dec = st, None
        st['iid'] = self.tree.insert('', 'end', values=self._vals(st))
        ratio = st['init'] / st['final'] if st['final'] else 0
        self.cv_d.delete('all')
        self.cv_d.create_text(10, 45, anchor='w', fill='#222', text=(
            "Audio compressé (%s) : %s → %s, ratio %.2f, %s s.  Cliquez sur « Décompresser »." % (
                st['method'], fmt_size(st['init']), fmt_size(st['final']), ratio, fmt_t(st['tc']))))

    def decompress(self):
        st = self.cur
        if not st:
            messagebox.showinfo("Audio", "Compressez d'abord l'audio.")
            return
        chs = self.chs
        self.app.run_jobs([lambda: decompress_audio(st, chs)], lambda r: self.on_decompressed(st, r),
                          "Décompression de l'audio…")

    def on_decompressed(self, st, r):
        self.dec = r
        self.tree.item(st['iid'], values=self._vals(st, r))
        self.draw(self.cv_d, r['decoded'][0], '#d1242f')

    def run_all(self):
        if self.chs is None:
            messagebox.showinfo("Audio", "Ouvrez d'abord un fichier MP3.")
            return
        chs, rate, q = self.chs, self.rate, self.q.get()

        def job(m):
            st = compress_audio(m, chs, rate, q)
            return st, decompress_audio(st, chs)

        def show(res):
            st, r = res
            self.tree.insert('', 'end', values=self._vals(st, r))
            self.dec = r
            self.draw(self.cv_d, r['decoded'][0], '#d1242f')
        self.app.run_jobs([(lambda m=m: job(m)) for m in AUD_METHODS], show,
                          "Comparaison des méthodes (peut prendre du temps)…")

    def save_blob(self):
        if not self.cur:
            return
        p = filedialog.asksaveasfilename(defaultextension=".bin")
        if p:
            with open(p, 'wb') as f:
                f.write(self.cur['blob'])

    def save(self):
        if not self.dec:
            return
        p = filedialog.asksaveasfilename(defaultextension=".mp3",
                                         filetypes=[("MP3", "*.mp3"), ("WAV", "*.wav")])
        if p:
            try:
                if p.lower().endswith('.wav'):
                    save_wav(p, self.dec['decoded'], self.dec['rate'])
                else:
                    save_mp3(p, self.dec['decoded'], self.dec['rate'])
            except Exception as e:
                messagebox.showerror("MP3", str(e))

    def stop(self):
        if winsound is not None:
            winsound.PlaySound(None, winsound.SND_PURGE)

    def play(self, which):
        if winsound is None:
            messagebox.showinfo("Audio", "La lecture n'est disponible que sous Windows.")
            return
        data = self.chs if which == 'orig' else (self.dec['decoded'] if self.dec else None)
        if not data:
            return
        path = os.path.join(tempfile.gettempdir(), 'compression_gui_%s.wav' % which)
        save_wav(path, data, self.rate)
        winsound.PlaySound(path, winsound.SND_FILENAME | winsound.SND_ASYNC)


# ----------------------------------------------------------------------------- Application
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Compression de données — Zstandard · Zlib · LZip · AVIF · DjVu · WMA · DTS · E-AC-3 · VP8")
        self.geometry("1120x800")
        try:
            ttk.Style().theme_use('vista')
        except tk.TclError:
            pass
        self.q = queue.Queue()
        self.busy = False
        self.status = tk.StringVar(value="Prêt")
        nb = ttk.Notebook(self)
        nb.pack(fill='both', expand=True)
        nb.add(TextTab(nb, self), text="  Texte  ")
        nb.add(ImageTab(nb, self), text="  Image  ")
        nb.add(AudioTab(nb, self), text="  Audio  ")
        bar = ttk.Frame(self)
        bar.pack(fill='x')
        ttk.Label(bar, textvariable=self.status).pack(side='left', padx=8, pady=3)
        self.pb = ttk.Progressbar(bar, mode='indeterminate', length=160)
        self.pb.pack(side='right', padx=8)

    def run_jobs(self, jobs, handler, label):
        if self.busy:
            messagebox.showinfo("En cours", "Un calcul est déjà en cours.")
            return
        self.busy = True
        self.status.set(label)
        self.pb.start(12)

        def worker():
            for job in jobs:
                try:
                    self.q.put(('row', handler, job()))
                except Exception:
                    self.q.put(('err', traceback.format_exc(), None))
            self.q.put(('done', None, None))
        threading.Thread(target=worker, daemon=True).start()
        self.after(100, self._poll)

    def _poll(self):
        try:
            while True:
                kind, a, b = self.q.get_nowait()
                if kind == 'row':
                    a(b)
                elif kind == 'err':
                    messagebox.showerror("Erreur", a)
                else:
                    self.busy = False
                    self.pb.stop()
                    self.status.set("Terminé")
                    return
        except queue.Empty:
            pass
        self.after(100, self._poll)


def main():
    if not HAS_TK:
        print("Tkinter est introuvable. Réinstallez Python depuis python.org en cochant 'tcl/tk and IDLE'.")
        sys.exit(1)
    App().mainloop()


if __name__ == '__main__':
    main()