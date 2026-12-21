"""Second proof of the root count. No import of the primary arithmetic or search.
Decimal intervals, derivatives in square-root rate, concavity and tangent tests."""

import csv
from collections import Counter
from decimal import Decimal as D
from decimal import getcontext
from functools import lru_cache
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
getcontext().prec = 42
base = Path(__file__).resolve().parent.parent / "docs/data"


def hull(l, h):
    return B(l.next_minus(), h.next_plus())


class B:
    __slots__ = ("h", "l")

    def __init__(self, l, h=None):
        self.l = D(l)
        self.h = self.l if h is None else D(h)
        assert self.l <= self.h

    def __neg__(self):
        return B(-self.h, -self.l)

    def __add__(a, b):
        b = to(b)
        return hull(a.l + b.l, a.h + b.h)

    __radd__ = __add__

    def __sub__(a, b):
        return a + (-to(b))

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        b = to(b)
        v = a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h
        return hull(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = to(b)
        assert b.l > 0
        return a * hull(1 / b.h, 1 / b.l)

    def __rtruediv__(a, b):
        return to(b) / a

    def sq(a):
        if a.l >= 0 or a.h <= 0:
            return a * a
        return B(0, max(a.l * a.l, a.h * a.h).next_plus())

    def sqrt(a):
        return hull(a.l.sqrt(), a.h.sqrt())

    def log(a):
        return hull(a.l.ln(), a.h.ln())

    def split(a):
        m = (a.l + a.h) / 2
        return B(a.l, m), B(m, a.h)

    def __repr__(a):
        return f"[{a.l},{a.h}]"


@lru_cache(None)
def const(s):
    return B(s)


def to(v):
    return v if isinstance(v, B) else const(v)


b1 = const("2.53")
a1 = b1 * const(".02483")
c = const(".57")


def terms(t, r, side, offset=c):
    # t=1/x, r=side*(k/x-x), x=sqrt(mean). D, D' and D'' below
    # are all scaled by t AFTER differentiation in x at fixed k.
    b = b1 + const(".931") * t
    a = a1 + (const(".02483") * const(".931") - const(".059")) * t
    m = b - const("3.4") * t
    M = const("1.1239") + const("1.1328") * t / m
    M1 = -const("1.1328") * b1 * (t / m).sq()
    M2 = -2 * M1 * b1 * t / m
    v = const(".9277") - const("3.6224") * t / (b - 2 * t)
    v1 = const("3.6224") * b1 * (t / (b - 2 * t)).sq()
    w = r + side * offset * t + 2 * a - b / 2
    s = 2 * a / ((w.sq() + 4 * a * b).sqrt() + w)
    d = b + a / s.sq()
    d0 = b1 + a1 / s.sq()
    p = (2 * side + t * (const(".5") - s) * (2 * a1 / s + b1)) / d
    pp = (2 * side * t - 2 * t * d0 * p + 2 * a * p.sq() / (s.sq() * s)) / d
    d1 = t * d0 - 2 * a * p / (s.sq() * s)
    d2 = (6 * a * p.sq() / s - 4 * a1 * t * p - 2 * a * pp) / (s.sq() * s)
    first = d1 / d - M1 / M + 2 * side * r
    second = d2 / d - (d1 / d).sq() - M2 / M + (M1 / M).sq() - 4 - 2 * side * r * t
    return s, p, d, M, v, first, second, v1 / v - first


def shape(side):
    X, Y = (
        (B(".023", ".317"), B("1.599", "2.051"))
        if side == 1
        else (B(".1", ".27"), B("1.899", "2.021"))
    )
    stack = [(X, Y, 0)]
    count = 0
    while stack:
        x, y, h = stack.pop()
        assert h < 36
        try:
            s, p, _, _, _, _, second, gain = terms(x, y, side)
            if (
                s.l > D(".013")
                and s.h < D(".5")
                and (second.h < -2 if side == 1 else (gain.l > D(".4") and p.h < 0))
            ):
                count += 1
                continue
        except AssertionError:
            pass
        if h % 2 == 0:
            stack.extend((a, y, h + 1) for a in x.split())
        else:
            stack.extend((x, b, h + 1) for b in y.split())
    print("Shape certificate", side, count, flush=True)


@lru_cache(None)
def lf(k):
    return B(factorial(k)).log()


def f(x, k, side):
    s, _, d, m, v, fp, fpp, _ = terms(1 / x, side * (k / x - x), side)
    y = (d * x / m).log() + 2 * k * x.log() - x.sq() - lf(k)
    if side < 0:
        y = v.log() - y
    return y, s - const(".07"), fp, fpp


def rootbox(r, k, side):
    return ((r.sq() + 4 * k).sqrt() - side * r) / 2


def rows():
    return list(csv.DictReader((base / "witnesses.csv").open()))


def certify():
    data = rows()
    assert all(row["cause"] in {"gain", "loss"} for row in data)
    bykey = {(int(r["k"]), 1 if r["cause"] == "loss" else -1): r for r in data}
    assert len(bykey) == len(data)
    got = set()
    for side, ks in [(1, range(16, 1824)), (-1, range(7, 71))]:
        for k in ks:
            zlo, zhi = (B("1.6"), B("2.05")) if side == 1 else (B("1.9"), B("2.02"))
            xlo, xhi = sorted(
                [rootbox(r, k, side) for r in [zlo, zhi]], key=lambda a: a.l
            )
            if k == 16 and side == 1:
                xlo = B(10).sqrt()
            mint, maxt = (D(".023"), D(".317")) if side == 1 else (D(".1"), D(".27"))
            assert (1 / xhi).l > mint and (1 / xlo).h < maxt
            if (k, side) in bykey:
                row = bykey[k, side]
                got.add((k, side))
                a, b, h, j = [
                    B(row[c]).sqrt()
                    for c in ["lower_lo", "lower_hi", "upper_lo", "upper_hi"]
                ]
                if (k, side) == (16, 1):
                    assert a.l == b.l == xlo.l
                else:
                    assert a.l > xlo.h and f(a, k, side)[0].h < 0
                assert f(b, k, side)[0].l > 0 and b.h < h.l and j.h < xhi.l
                idx = 0 if side == 1 else 1
                assert f(h, k, side)[idx].l > 0 and f(j, k, side)[idx].h < 0
            elif side == 1:
                # Upper bound at a tangent point, using curvature <= -2.
                x = (xlo.l + xhi.h) / 2
                for _ in range(6):
                    val, _, first, second = f(B(x), k, side)
                    x -= first.l / second.l
                assert xlo.h < x < xhi.l
                val, _, first, _ = f(B(x), k, side)
                assert (val + first.sq() / 4).h < 0
            else:
                # If the gate is always closed or gain never positive, done.
                if f(xlo, k, side)[1].h < 0 or f(xhi, k, side)[0].h < 0:
                    continue
                # At s=.07 the gain is still negative, and s decreases.
                u = B(".43")
                A = u * (b1 + 2 * a1 / B(".07"))
                C = (
                    k
                    + c
                    + u
                    * (B(".931") + 2 * (B(".02483") * B(".931") - B(".059")) / B(".07"))
                )
                gate = (A + (A.sq() + 4 * C).sqrt()) / 2
                assert xlo.h < gate.l < gate.h < xhi.l and f(gate, k, side)[0].h < 0
    assert got == set(bykey)
    print("Independently isolated", len(got), "nonempty rate intervals")
    events = []
    for row in data:
        for p, inc in [("lower", 1), ("upper", -1)]:
            l, h = D(row[p + "_lo"]), D(row[p + "_hi"])
            assert 0 <= h - l <= D("1e-11")
            events.append((l, h, inc, row["cause"]))
    events.sort()
    active = Counter()
    overlaps = Counter()
    comp = []
    ints = []
    last = D(0)
    for l, h, inc, src in events:
        assert l > last and int(l) == int(h)
        last = h
        if not sum(active.values()):
            start = (l, h)
        active[src] += inc
        assert active[src] >= 0
        overlaps[active["loss"], active["gain"]] += 1
        if not sum(active.values()):
            comp.append((*start, l, h))
            ints.extend(range(10 if start[0] == 10 else int(start[0]) + 1, int(l) + 1))
    assert not sum(active.values())
    read = [
        tuple(map(D, r[:4]))
        for r in list(csv.reader((base / "components.csv").open()))[1:]
    ]
    assert comp == read and ints == list(
        map(int, (base / "integer_means.txt").read_text().split())
    )
    assert len(comp) == 783 and len(ints) == 1337
    # Total length with the bracket direction chosen separately at each end.
    assert sum(c - b for a, b, c, d in comp) > D("1338.97448536")
    assert sum(d - a for a, b, c, d in comp) < D("1338.97448538")
    assert any(b < D("39.417") and c > D("854.020") for a, b, c, d in comp)
    assert comp[-1][3] < D("1584.303")

    # Rates used in the manuscript and the comparison with SGCL.
    for rate, expected in {
        "10.5": set(),
        "14.05": {("loss", 21)},
        "26": {("gain", 16), ("loss", 35)},
        "28.448": {("gain", 18), ("loss", 38)},
        "28.45": {("loss", 38)},
        "51.915": {("gain", 38), ("loss", 64), ("loss", 65)},
    }.items():
        actual = set()
        for row in data:
            if D(row["lower_hi"]) < D(rate) < D(row["upper_lo"]):
                actual.add((row["cause"], int(row["k"])))
            else:
                assert D(rate) < D(row["lower_lo"]) or D(row["upper_hi"]) < D(rate)
        assert actual == expected, (rate, actual)
    print("Union, integer rates and overlap counts verified", overlaps)


if __name__ == "__main__":
    shape(1)
    shape(-1)
    certify()
