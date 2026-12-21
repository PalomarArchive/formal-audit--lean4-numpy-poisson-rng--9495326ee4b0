"""Determine exactly the universally valid additive shifts on the 10^-6 grid."""

import sys
from functools import partial

from atlas import logfac
from bounds import I, N
from verify import check, repair, tmax

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def endpoint(c):
    X = I(0, tmax.hi)
    for case, sign, a, b in [
        ("tail", 1, ".004", ".013"),
        ("lefttail", -1, ".004", ".013"),
        ("left", -1, ".013", ".07"),
        ("up", 1, ".013", ".5"),
        ("up", -1, ".07", ".5"),
        ("lo", 1, ".07", ".5"),
        ("lo", -1, ".07", ".5"),
    ]:
        for d in [c - 1, c] if case == "lo" else [c - 1 if sign == 1 else c]:
            fn = partial(repair, mode=case, sign=sign, d=d)
            check(f"{case} {sign} {d}", fn, X, I(N(a).lo, N(b).hi))


def obstruction(mu, k, c, side):
    x = N(mu)
    b = N(".931") + N("2.53") * x.sqrt()
    a = N(".02483") * b - N(".059")
    M = N("1.1239") + N("1.1328") / (b - N("3.4"))
    distance = side * (k + (1 if side == 1 else 0) - x - N(c))
    assert distance.lo > 0
    h = b / 2 - 2 * a - distance
    s = (h + (h * h + 4 * a * b).sqrt()) / (2 * b)
    logH = ((b + a / (s * s)) / M).log() + k * x.log() - x - logfac(k)
    print(mu, k, c, side, logH, flush=True)
    assert logH.lo > N("3e-8").hi


if __name__ == "__main__":
    obstruction("24.132846", 33, ".444988", 1)
    obstruction("357.1614", 327, ".455344", -1)
    for shift in sys.argv[1:] or [".444989", ".455343"]:
        endpoint(N(shift))
