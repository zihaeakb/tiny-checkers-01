import json
import os
import sys
import urllib.request

U = os.environ.get("MAKEFUN_ENV_URL") or sys.exit("no env")
FILES = "abcdefgh"
MATE = 100000
KV = 130
ND = int(os.environ.get("TC_NODES", "6000"))

STEP = [[-1] * 4 for _ in range(32)]
JUMP = [[-1] * 4 for _ in range(32)]
for _s in range(32):
    _r, _f = _s >> 2, (_s & 3) * 2 + (_s >> 2 & 1)
    for _d, (_dr, _df) in enumerate(((1, -1), (1, 1), (-1, -1), (-1, 1))):
        _r1, _f1 = _r + _dr, _f + _df
        if 0 <= _r1 < 8 and 0 <= _f1 < 8:
            STEP[_s][_d] = _r1 * 4 + (_f1 >> 1)
        _r2, _f2 = _r + 2 * _dr, _f + 2 * _df
        if 0 <= _r2 < 8 and 0 <= _f2 < 8:
            JUMP[_s][_d] = _r2 * 4 + (_f2 >> 1)
CR = (0xF0000000, 0xF)

_ADV = [0, 1, 3, 6, 10, 15, 22, 0]
MP = [0] * 32  # man
KP = [0] * 32  # king
for _s in range(32):
    _r, _f = _s >> 2, (_s & 3) * 2 + (_s >> 2 & 1)
    _v = _ADV[_r]
    if 2 <= _r <= 5 and 2 <= _f <= 5:
        _v += 4
    if _f == 0 or _f == 7:
        _v -= 2
    if _r == 0:
        _v += 6 if _f in (2, 6) else (3 if _f == 4 else 0)
    MP[_s] = _v
    _c = min(_f, 7 - _f) + min(_r, 7 - _r)
    KP[_s] = 4 * _c - 8

def _xr(_s):
    _s ^= _s >> 12
    _s ^= (_s << 25) & 0xFFFFFFFFFFFFFFFF
    _s ^= _s >> 27
    return (_s * 0x2545F4914F6CDD1D) & 0xFFFFFFFFFFFFFFFF


_z = 0x9E3779B97F4A7C15
def _nx():
    global _z
    _z = _xr(_z)
    return _z


Z = [[_nx() for _ in range(32)] for _ in range(4)]  # 0 bm, 1 bk, 2 wm, 3 wk
ZS = _nx()
ZQ = [_nx() for _ in range(41)]
ZC = [_nx() for _ in range(129)]

TS = 1 << 18
TM = TS - 1
_ttk = [0] * TS
_tts = [0] * TS
_ttd = [-1] * TS
_ttf = [0] * TS
_ttm = [0] * TS
_ttc = [0] * TS
_ttg = [0] * TS  # generation stamp: a move only reads its own generation
_gen = [0]


class E:
    __slots__ = ("b", "w", "k", "s", "q", "h", "bal", "mat", "pc", "ply",
                 "cap", "nodes", "limit", "abort", "kil", "kilc", "his",
                 "stack", "genid")

    def __init__(self, b, w, k, s, q, cap):
        self.b, self.w, self.k = b, w, k
        self.s, self.q, self.cap = s, q, cap
        self.ply = 0
        self.nodes = 0
        self.limit = 0
        self.abort = False
        self.kil = [0] * 256
        self.kilc = [0] * 256
        self.his = [0] * 2048
        self.stack = []
        bal = mat = pc = 0
        h = 0
        for bb, sg in ((b, 1), (w, -1)):
            m = bb
            while m:
                l = m & -m
                sq = l.bit_length() - 1
                m ^= l
                kg = (k >> sq) & 1
                q = sq if sg > 0 else 31 - sq
                bal += sg * ((KV + KP[q]) if kg else (100 + MP[q]))
                mat += sg * (KV if kg else 100)
                h ^= Z[(0 if sg > 0 else 2) + kg][sq]
                pc += 1
        if s:
            h ^= ZS
        self.bal, self.mat, self.pc, self.h = bal, mat, pc, h

    def ev(self):
        t = self.mat * (24 - self.pc)
        tr = t // 96 if t >= 0 else -((-t) // 96)
        sc = self.bal + tr
        return sc if self.s == 0 else -sc

    def _jumps(self, frm, sq, king, dirs, occ, them, taken, mv, cp):
        anyf = False
        for d in dirs:
            land = JUMP[sq][d]
            if land < 0 or (occ >> land) & 1:
                continue
            mid = STEP[sq][d]
            if not (them >> mid) & 1:
                continue
            anyf = True
            t = taken | (1 << mid)
            if not king and (CR[self.s] >> land) & 1:
                mv.append(frm | (land << 5) | 1024)
                cp.append(t)
            else:
                self._jumps(frm, land, king, dirs, occ & ~(1 << mid),
                            them & ~(1 << mid), t, mv, cp)
        if not anyf and taken:
            mv.append(frm | (sq << 5))
            cp.append(taken)

    def gen(self):
        us = self.b if self.s == 0 else self.w
        them = self.w if self.s == 0 else self.b
        occ = self.b | self.w
        mv, cp = [], []
        m = us
        while m:
            l = m & -m
            sq = l.bit_length() - 1
            m ^= l
            king = (self.k >> sq) & 1
            dirs = (0, 1, 2, 3) if king else ((0, 1) if self.s == 0 else (2, 3))
            self._jumps(sq, sq, king, dirs, occ & ~(1 << sq), them, 0, mv, cp)
        if mv:
            return mv, cp
        m = us
        while m:
            l = m & -m
            sq = l.bit_length() - 1
            m ^= l
            king = (self.k >> sq) & 1
            dirs = (0, 1, 2, 3) if king else ((0, 1) if self.s == 0 else (2, 3))
            for d in dirs:
                to = STEP[sq][d]
                if to >= 0 and not (occ >> to) & 1:
                    mv.append(sq | (to << 5) |
                              (1024 if not king and (CR[self.s] >> to) & 1 else 0))
                    cp.append(0)
        return mv, cp

    def make(self, mv, caps):
        frm = mv & 31
        to = (mv >> 5) & 31
        crown = mv & 1024
        self.stack.append((self.b, self.w, self.k, self.s, self.q, self.h,
                           self.bal, self.mat, self.pc, self.ply))
        us = self.s
        wask = (self.k >> frm) & 1
        if us == 0:
            self.w &= ~caps
        else:
            self.b &= ~caps
        t = caps
        while t:
            l = t & -t
            sq = l.bit_length() - 1
            t ^= l
            ek = (self.k >> sq) & 1
            if us == 0:  # captured a white piece
                self.bal += (KV if ek else 100) + (KP[31 - sq] if ek else MP[31 - sq])
                self.mat += KV if ek else 100
                self.h ^= Z[2 + ek][sq]
            else:
                self.bal -= (KV if ek else 100) + (KP[sq] if ek else MP[sq])
                self.mat -= KV if ek else 100
                self.h ^= Z[ek][sq]
            self.pc -= 1
        if us == 0:
            self.bal -= (KV if wask else 100) + (KP[frm] if wask else MP[frm])
            self.mat -= KV if wask else 100
            self.h ^= Z[wask][frm]
            self.b &= ~(1 << frm)
            self.b |= 1 << to
            nowk = 1 if wask or crown else 0
            self.bal += (KV if nowk else 100) + (KP[to] if nowk else MP[to])
            self.mat += KV if nowk else 100
            self.h ^= Z[nowk][to]
        else:
            self.bal += (KV if wask else 100) + (KP[31 - frm] if wask else MP[31 - frm])
            self.mat += KV if wask else 100
            self.h ^= Z[2 + wask][frm]
            self.w &= ~(1 << frm)
            self.w |= 1 << to
            nowk = 1 if wask or crown else 0
            self.bal -= (KV if nowk else 100) + (KP[31 - to] if nowk else MP[31 - to])
            self.mat -= KV if nowk else 100
            self.h ^= Z[2 + nowk][to]
        self.k &= ~caps
        if wask:
            self.k &= ~(1 << frm)
            self.k |= 1 << to
        elif nowk:
            self.k |= 1 << to
        self.q = 0 if caps else self.q + 1
        self.s ^= 1
        self.h ^= ZS
        self.ply += 1

    def unmake(self):
        (self.b, self.w, self.k, self.s, self.q, self.h, self.bal,
         self.mat, self.pc, self.ply) = self.stack.pop()

    def sr(self, depth, alpha, beta, ply):
        self.nodes += 1
        if self.limit and self.nodes >= self.limit:
            self.abort = True
            return 0
        if self.q >= 40:
            return 0
        mv, cp = self.gen()
        n = len(mv)
        if n == 0:
            return -MATE + ply
        if self.ply >= self.cap:
            return 0
        cap = cp[0] != 0
        if ply >= 128 or (depth <= 0 and not cap):
            return self.ev()
        if depth < 0:
            depth = 0
        key = self.h ^ ZQ[self.q]
        left = self.cap - self.ply
        if left <= 128:
            key ^= ZC[left]
        slot = key & TM
        ttm = -1
        ttc = 0
        if _ttk[slot] == key and _ttg[slot] == self.genid:
            ttm = _ttm[slot]
            ttc = _ttc[slot]
            if _ttd[slot] >= depth:
                sc = _tts[slot]
                if sc > MATE - 128:
                    sc -= ply
                elif sc < -MATE + 128:
                    sc += ply
                fl = _ttf[slot]
                if fl == 1 or (fl == 2 and sc >= beta) or (fl == 3 and sc <= alpha):
                    return sc
        sd = []
        for i in range(n):
            m = mv[i]
            c = cp[i]
            if m == ttm and c == ttc:
                s = 600000000
            elif c:
                s = 500000000 + (c.bit_count() * 4 +
                                 (c & self.k).bit_count()) * 2 + (1 if m & 1024 else 0)
            elif m & 1024:
                s = 400000000
            elif m == self.kil[ply * 2] and c == self.kilc[ply * 2]:
                s = 300000001
            elif m == self.kil[ply * 2 + 1] and c == self.kilc[ply * 2 + 1]:
                s = 300000000
            else:
                s = self.his[self.s * 1024 + (m & 1023)]
            sd.append((-s, m, c))
        sd.sort()
        best = -MATE - 1
        bm = mv[0]
        bc = cp[0]
        a0 = alpha
        for _, m, c in sd:
            self.make(m, c)
            sc = -self.sr(depth - 1, -beta, -alpha, ply + 1)
            self.unmake()
            if self.abort:
                return 0
            if sc > best:
                best = sc
                bm = m
                bc = c
            if sc > alpha:
                alpha = sc
            if alpha >= beta:
                if c == 0 and not (m & 1024):
                    if not (self.kil[ply * 2] == m and self.kilc[ply * 2] == 0):
                        self.kil[ply * 2 + 1] = self.kil[ply * 2]
                        self.kilc[ply * 2 + 1] = self.kilc[ply * 2]
                        self.kil[ply * 2] = m
                        self.kilc[ply * 2] = 0
                    self.his[self.s * 1024 + (m & 1023)] += depth * depth + 1
                break
        _ttk[slot] = key
        _ttg[slot] = self.genid
        if best > MATE - 128:
            _tts[slot] = best + ply
        elif best < -MATE + 128:
            _tts[slot] = best - ply
        else:
            _tts[slot] = best
        _ttd[slot] = depth
        _ttm[slot] = bm
        _ttc[slot] = bc
        _ttf[slot] = 3 if best <= a0 else (2 if best >= beta else 1)
        return best

    def ch(self, nodes):
        mv, cp = self.gen()
        n = len(mv)
        if n == 1:
            return mv[0], cp[0]
        _gen[0] += 1
        self.genid = _gen[0]
        self.kil = [0] * 256
        self.kilc = [0] * 256
        self.his = [0] * 2048
        self.nodes = 0
        self.limit = 0
        self.abort = False
        order = list(range(n))
        bm, bc = mv[0], cp[0]
        for d in range(1, 65):
            self.limit = 0 if d == 1 else nodes
            alpha = -MATE - 1
            sd = []
            for i in order:
                m, c = mv[i], cp[i]
                self.make(m, c)
                sc = -self.sr(d - 1, -MATE - 1, -alpha, 1)
                self.unmake()
                if self.abort:
                    break
                sd.append((sc, i))
                if sc > alpha:
                    alpha = sc
            if self.abort:
                break
            sd.sort(reverse=True)
            order = [i for _, i in sd]
            bm, bc = mv[order[0]], cp[order[0]]
            if sd[0][0] >= MATE - 128:
                break
        return bm, bc

    def _p(self, sq, caps, path, to, king, dirs, occ, them):
        if sq == to and caps == 0:
            return path
        for d in dirs:
            land = JUMP[sq][d]
            if land < 0 or (occ >> land) & 1:
                continue
            mid = STEP[sq][d]
            if not (them >> mid) & 1:
                continue
            t = caps & ~(1 << mid)
            if not king and (CR[self.s] >> land) & 1:
                if land == to and t == 0:
                    return path + [land]
                continue
            r = self._p(land, t, path + [land], to, king, dirs,
                           occ & ~(1 << mid), them & ~(1 << mid))
            if r:
                return r
        return None

    def fp(self, frm, to, caps):
        if caps == 0:
            return [frm, to]
        king = (self.k >> frm) & 1
        dirs = (0, 1, 2, 3) if king else ((0, 1) if self.s == 0 else (2, 3))
        occ = (self.b | self.w) & ~(1 << frm)
        them = self.w if self.s == 0 else self.b
        r = self._p(frm, caps, [frm], to, king, dirs, occ, them)
        return r


def post(path, body):
    req = urllib.request.Request(
        U + path, data=json.dumps(body).encode(),
        headers={"content-type": "application/json"})
    with urllib.request.urlopen(req) as res:
        return json.load(res)


def nm(sq):
    r, f = sq >> 2, (sq & 3) * 2 + (sq >> 2 & 1)
    return FILES[f] + str(r + 1)


def ps(pos):
    f = pos.split()
    b = w = k = 0
    for i, ch in enumerate(f[0]):
        if ch == "b":
            b |= 1 << i
        elif ch == "B":
            b |= 1 << i
            k |= 1 << i
        elif ch == "w":
            w |= 1 << i
        elif ch == "W":
            w |= 1 << i
            k |= 1 << i
    return b, w, k, 0 if f[1] == "b" else 1, int(f[2])


def main():
    while True:
        g = post("/game", {})
        if g.get("status") == "done":
            break
        while g.get("status") == "your_move":
            b, w, k, side, q = ps(g["position"])
            e = E(b, w, k, side, q, g.get("max_plies", 400))
            e.ply = g.get("plies", 0)
            m, c = e.ch(ND)
            frm, to = m & 31, (m >> 5) & 31
            path = e.fp(frm, to, c)
            if path is None:
                sys.stderr.write(f"PATH MISS {frm}->{to} caps={c}\n")
                mv = None
                for lm in g["legal_moves"]:
                    sqs = [lm[i:i + 2] for i in range(0, len(lm), 2)]
                    if sqs[0] == nm(frm) and sqs[-1] == nm(to):
                        mv = lm
                        break
                if mv is None:
                    mv = g["legal_moves"][0]
            else:
                mv = "".join(nm(s) for s in path)
            try:
                g = post("/move", {"game": g["game"], "move": mv})
            except Exception:
                sys.stderr.write(f"ILLEGAL? {mv} pos={g['position']}\n")
                for lm in g["legal_moves"]:
                    try:
                        g = post("/move", {"game": g["game"], "move": lm})
                        break
                    except Exception:
                        continue
                else:
                    sys.exit("no legal move accepted")
        print(f"game {g.get('game')}: {g.get('outcome')} by {g.get('reason')}",
              file=sys.stderr)
    print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, "
          f"{g.get('losses')} lost", file=sys.stderr)


if __name__ == "__main__":
    main()
