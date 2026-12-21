"""Certify the failure interval and the table-shift repair. Run with assertions."""

import sys
from functools import lru_cache, partial

from bounds import LOG2PI, PI, I, N, P, S, span

if not __debug__:
    raise RuntimeError("Assertions required")
zero = N(0)
one = N(1)
half = N(".5")
tmax = N(".316228")
assert tmax.lo**2 * 10 > S * S
# phi(y) = integral_0^1 (1-r)/(1+y*r) dr, decreasing, derivative increasing.


@lru_cache(65536)
def phi_point(n):
    x = P(n)
    if abs(n) * 10 <= S:
        p, q = (zero, zero)
        for j in range(23, -1, -1):
            p = one / ((j + 1) * (j + 2)) - x * p
            q = -one * (j + 1) / ((j + 2) * (j + 3)) - x * q
        # Both series have coefficients bounded by one.
        return (p + I(-2, 2), q + I(-2, 2))
    log = (1 + x).log()
    return (((1 + x) * log - x) / (x * x), (2 * x - (2 + x) * log) / (x * x * x))


def phi(x):
    p, a = phi_point(x.lo)
    q, b = phi_point(x.hi)
    return (I(q.lo, p.hi), I(a.lo, b.hi))


class J:
    """Natural interval extension with two first derivatives."""

    __slots__ = ("v", "x", "y")

    def __init__(self, v, x=zero, y=zero):
        self.v, self.x, self.y = (v, x, y)

    def __add__(a, b):
        if type(b) != J:
            return J(a.v + b, a.x, a.y)
        return J(a.v + b.v, a.x + b.x, a.y + b.y)

    __radd__ = __add__

    def __neg__(a):
        return J(-a.v, -a.x, -a.y)

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if type(b) != J:
            return J(a.v * b, a.x * b, a.y * b)
        return J(a.v * b.v, a.x * b.v + a.v * b.x, a.y * b.v + a.v * b.y)

    __rmul__ = __mul__

    def __truediv__(a, b):
        if type(b) != J:
            return J(a.v / b, a.x / b, a.y / b)
        u = a.v / b.v
        return J(u, (a.x - u * b.x) / b.v, (a.y - u * b.y) / b.v)

    def __rtruediv__(a, b):
        return J(one * b) / a

    def log(a):
        return J(a.v.log(), a.x / a.v, a.y / a.v)

    def sqrt(a):
        r = a.v.sqrt()
        return J(r, a.x / (2 * r), a.y / (2 * r))


def val(a):
    return a.v if type(a) == J else a


def dev(x):
    p, q = phi(val(x))
    return J(p, q * x.x, q * x.y) if type(x) == J else p


def pars(t):
    B = N("2.53") + N(".931") * t
    A = N(".02483") * B - N(".059") * t
    M = N("1.1239") + N("1.1328") * t / (B - N("3.4") * t)
    v = N(".9277") - N("3.6224") * t / (B - 2 * t)
    return (A, B, M, v)


def logheight(t, z, D, M, kind):
    w = 1 + t * z
    q = t * t / w
    # sign of the first neglected term in Stirling's series
    h = (D / M).log() - half * (LOG2PI + w.log()) - z * z * dev(t * z)
    if kind == "left":
        return h + w.log()
    if kind == "up":
        return h - q / 12 + q * q * q / 360
    if kind == "lo":
        return h - q / 12
    if kind == "tight":
        return h - q / 12 + q * q * q / 360 - q * q * q * q * q / 1260
    raise RuntimeError


def repair(t, s, mode, sign, d):
    A, B, M, v = pars(t)
    D = B + A / (s * s)
    Y = (half - s) * (B + 2 * A / s)
    z = sign * Y + d * t
    if mode == "lo":
        if val(1 + t * z).lo <= 0:
            raise ValueError
        return (logheight(t, z, D, M, "lo") - v.log(), zero)
    if mode.startswith("left"):
        # k<=lambda-Y/t+.445. Use p_k=(k+1)/lambda p_{k+1}.
        if type(t) == J and val(1 + t * z).hi < 0:
            return (1 + t * 0, zero)
        if val(z + t).hi >= 0:
            raise ValueError
        f = -logheight(t, z + t, D, M, "left")
    else:
        # The upper log bound is concave for k>=1. Use the inward
        # endpoint tangent on the standardized bin interval.
        if (
            val(1 + t * (z + sign * t)).lo <= val(t * t).hi
            or val(1 + t * z).lo <= val(t * t).hi
        ):
            raise ValueError
        f = -logheight(t, z, D, M, "up")
    if mode in ("tail", "lefttail"):
        f = f + s.log()
    if mode.startswith("left"):
        return (f, zero)
    x = val(z)
    T = val(t)
    w = 1 + T * x
    q = T * T / w
    p, dp = phi(T * x)
    slope = (
        -2 * x * p - x * x * T * dp - T / (2 * w) + (q / 12 - q * q * q / 120) * T / w
    )
    return (f, I(0, max(0, (sign * slope * T).hi)))


def fail(t, e):
    A, B, M, _ = pars(t)
    z = N("1.629636") + (N(".85578") + e) * t
    y = z + N(".57") * t
    d = B / 2 - 2 * A - y
    s = (d + (d * d + 4 * A * B).sqrt()) / (2 * B)
    if val(s).lo <= N(".013").hi or val(s).hi >= half.lo:
        raise ValueError
    return (
        logheight(t, z, B + A / (s * s), M, "tight") - N(".04") * t * t * t * t * t,
        zero,
    )


def check(name, fn, X, Y):
    stack = [(X, Y, 0)]
    count = depth = 0
    while stack:
        x, y, j = stack.pop()
        score = None
        try:
            r, b = fn(J(x, one), J(y, zero, one))
            if r.v.lo > b.hi:
                count += 1
                depth = max(depth, j)
                continue
            m, _ = fn(x.mid(), y.mid())
            px = (r.x * (x - x.mid())).mag()
            py = (r.y * (y - y.mid())).mag()
            if m.lo > px + py + b.hi:
                count += 1
                depth = max(depth, j)
                continue
            score = px > py
        except (ZeroDivisionError, ValueError):
            pass
        if j > 65:
            raise RuntimeError(name, x, y, fn(x.mid(), y.mid()))
        if score is None:
            score = (x.hi - x.lo) * (Y.hi - Y.lo) > (y.hi - y.lo) * (X.hi - X.lo)
        if score:
            stack.extend((p, y, j + 1) for p in x.split())
        else:
            stack.extend((x, p, j + 1) for p in y.split())
    print(name, count, depth, flush=True)


def mode_check():
    # The bin with k=floor(mu) never loses mass, even at a shift crossing.
    for i in range(20):
        t = I(i * tmax.hi // 20, ((i + 1) * tmax.hi + 19) // 20)
        A, B, M, _ = pars(t)
        s = half - N(".57") * t / B
        assert s.lo > 0
        D = B + A / (s * s)
        assert (D / M / (2 * PI * (1 - t * t)).sqrt()).hi < S
    print("mode 20", flush=True)


if __name__ == "__main__":
    if set(sys.argv[1:]) - {"failure", "repair"}:
        raise SystemExit("Usage: python verify.py [failure] [repair]")
    mode_check()
    if len(sys.argv) == 1 or "failure" in sys.argv:
        X = span(".0342393", ".156174")
        assert X.lo**2 * 853 < S * S and X.hi**2 * 41 > S * S
        check("failure", fail, X, span("-.5", ".5"))
    if len(sys.argv) == 1 or "repair" in sys.argv:
        for mode, sign, left, right in [
            ("tail", 1, ".004", ".013"),
            ("lefttail", -1, ".004", ".013"),
            ("left", -1, ".013", ".07"),
            ("up", 1, ".013", ".5"),
            ("up", -1, ".07", ".5"),
            ("lo", 1, ".07", ".5"),
            ("lo", -1, ".07", ".5"),
        ]:
            for d in (
                ["-.555", ".445"]
                if mode == "lo"
                else ["-.555" if sign == 1 else ".445"]
            ):
                fn = partial(repair, mode=mode, sign=sign, d=N(d))
                check(f"{mode} {sign} {d}", fn, I(0, tmax.hi), span(left, right))
