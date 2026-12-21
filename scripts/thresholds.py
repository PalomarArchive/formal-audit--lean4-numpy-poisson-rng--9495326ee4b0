"""Real-valued shift thresholds, including identification of the two critical bins."""

from functools import partial

import audit
from audit import B, D
from bounds import I, N, S, span
from verify import J, check, half, logheight, pars, repair, tmax, val, zero

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def local(t, s, side, d):
    A, B0, M, _ = pars(t)
    z = side * (half - s) * (B0 + 2 * A / s) + d * t
    if val(1 + t * z).lo <= val(t * t).hi:
        raise ValueError
    if type(t) == J and val(t).lo > 0:
        rate = 1 / (val(t) * val(t))
        k = rate + val(z) / val(t)
        L, R, P, Q = (23, 25, 32, 34) if side == 1 else (330, 385, 299, 360)
        r = val(side * z)
        small = span("1.78", "1.83") if side == 1 else span("1.575", "1.62")
        if (
            small.lo < r.lo <= r.hi < small.hi
            and L * S < rate.lo <= rate.hi < R * S
            and P * S < k.lo <= k.hi < Q * S
        ):
            return t * 0 + 1, zero
    return -logheight(t, z, B0 + A / (s * s), M, "up"), zero


def exclude():
    X = I(0, tmax.hi)
    for side, c in [(1, N(".444988")), (-1, N(".455344"))]:
        d = c - 1 if side == 1 else c
        check(
            "edge " + str(side),
            partial(local, side=side, d=d),
            X,
            span(".013" if side == 1 else ".07", ".5"),
        )
        for mode, sg, l, h in [
            ("tail", 1, ".004", ".013"),
            ("lefttail", -1, ".004", ".013"),
            ("left", -1, ".013", ".07"),
            ("lo", 1, ".07", ".5"),
            ("lo", -1, ".07", ".5"),
        ]:
            for delta in [c - 1, c] if mode == "lo" else [c - 1 if sg == 1 else c]:
                check(
                    mode + " " + str(sg) + " " + str(delta),
                    partial(repair, mode=mode, sign=sg, d=delta),
                    X,
                    span(l, h),
                )


def shiftbox(side):
    return B(".444988", ".444989") if side == 1 else B(".455343", ".455344")


def offset(side, c):
    return 1 - c if side == 1 else -c


def region(side):
    if side == 1:
        return B(".19", ".22"), B("1.78", "1.83")
    return B(".05", ".06"), B("1.575", "1.62")


def shape(side):
    T, R = region(side)
    stack = [(T, R, 0)]
    n = 0
    while stack:
        t, r, i = stack.pop()
        assert i < 40
        try:
            s, _, _, _, _, _, fpp, _ = audit.terms(
                t, r, side, offset(side, shiftbox(side))
            )
            if fpp.h < -1 and s.l > D(".013") and s.h < D(".5"):
                n += 1
                continue
        except AssertionError:
            pass
        if i % 2:
            stack.extend((a, r, i + 1) for a in t.split())
        else:
            stack.extend((t, a, i + 1) for a in r.split())
    print("Curvature", side, n, flush=True)


def logarithm(x, k, side, c):
    _, _, d, m, _, fp, fpp, _ = audit.terms(
        1 / x, side * (k / x - x), side, offset(side, c)
    )
    F = (d * x / m).log() + 2 * k * x.log() - x.sq() - audit.lf(k)
    return F, fp, fpp


def maximum(k, side, c):
    T, R = region(side)
    xl, xh = sorted(
        (audit.rootbox(B(r), k, side) for r in [R.l, R.h]), key=lambda x: x.l
    )
    assert (1 / xh).l > T.l and (1 / xl).h < T.h
    l, h = xl.h, xh.l
    assert logarithm(B(l), k, side, c)[1].l > 0 and logarithm(B(h), k, side, c)[1].h < 0
    x = (l + h) / 2
    for j in range(8):
        F, p, q = logarithm(B(x), k, side, c)
        assert q.h < 0
        x -= p.l / q.l
        assert l < x < h
    F, p, q = logarithm(B(x), k, side, c)
    return B(F.l, (F + p.sq() / 2).h), x


def threshold(side):
    # Bracket the unique zero of the maximum log-height in the critical bin.
    # Even at the unsafe end of this small bracket all other bins are safe.
    if side == 1:
        k = 33
        a, b = D(".4449885496229810250270783"), D(".4449885496229810250270785")
        ks = [33]
    else:
        k = 327
        a, b = D(".4553434417197787394310636"), D(".4553434417197787394310638")
        ks = range(300, 360)
    assert shiftbox(side).l < a < b < shiftbox(side).h
    lo, hi = (a, b) if side == 1 else (b, a)
    F, _ = maximum(k, side, B(lo))
    G, _ = maximum(k, side, B(hi))
    assert F.l > 0 and G.h < 0
    print("Critical bin", k, "shift bracket", a, b, "sign bounds", F.l, G.h)
    # Verify existence of an interior maximum on the entire narrow bracket.
    _, R = region(side)
    xl, xh = sorted(
        (audit.rootbox(B(r), k, side) for r in [R.l, R.h]), key=lambda x: x.l
    )
    assert logarithm(xl, k, side, B(a, b))[1].l > 0
    assert logarithm(xh, k, side, B(a, b))[1].h < 0
    assert (
        (xl.sq().l > 23 and xh.sq().h < 25)
        if side == 1
        else (xl.sq().l > 330 and xh.sq().h < 385)
    )
    for j in ks:
        if j != k:
            m, _ = maximum(j, side, B(lo))
            assert m.h < 0, (j, m)
    print("All other candidate bins excluded", len(ks) - 1, flush=True)


if __name__ == "__main__":
    for side in [1, -1]:
        shape(side)
        threshold(side)
    exclude()
