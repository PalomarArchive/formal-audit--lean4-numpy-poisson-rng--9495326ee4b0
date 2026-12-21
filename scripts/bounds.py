"""Closed intervals, fixed-point endpoints stored as arbitrary precision integers."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt

S = 10**24


class I:
    __slots__ = ("hi", "lo")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = (lo, hi)

    def __repr__(self):
        return f"[{self.lo / S:.13g}, {self.hi / S:.13g}]"

    def __add__(x, y):
        if type(y) == int:
            y = N(y)
        if type(y) != I:
            return NotImplemented
        return I(x.lo + y.lo, x.hi + y.hi)

    __radd__ = __add__

    def __neg__(x):
        return I(-x.hi, -x.lo)

    def __sub__(x, y):
        return x + -y

    def __rsub__(x, y):
        return y + -x

    def __mul__(x, y):
        if type(y) == int:
            return I(x.lo * y, x.hi * y) if y >= 0 else I(x.hi * y, x.lo * y)
        if type(y) != I:
            return NotImplemented
        a, b, c, d = (x.lo, x.hi, y.lo, y.hi)
        p = (a * c, a * d, b * c, b * d)
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def inv(x):
        if x.lo <= 0 <= x.hi:
            raise ZeroDivisionError
        return I(S * S // x.hi, -(-S * S // x.lo))

    def __truediv__(x, y):
        if type(y) == int:
            assert y > 0
            return I(x.lo // y, -(-x.hi // y))
        if type(y) != I:
            return NotImplemented
        return x * y.inv()

    def __rtruediv__(x, y):
        return y * x.inv()

    def sqrt(x):
        if x.lo < 0:
            raise ValueError
        return I(isqrt(x.lo * S), isqrt(x.hi * S) + 1)

    def log(x):
        if x.lo <= 0:
            raise ValueError
        return I(log_point(x.lo).lo, log_point(x.hi).hi)

    def mid(x):
        return P((x.lo + x.hi) // 2)

    def mag(x):
        return max(abs(x.lo), abs(x.hi))

    def split(x):
        m = (x.lo + x.hi) // 2
        assert x.lo < m < x.hi
        return (I(x.lo, m), I(m, x.hi))


def P(n):
    return I(n, n)


@lru_cache(None)
def N(x):
    assert isinstance(x, (str, int))
    f = Fraction(x) * S
    return I(f.numerator // f.denominator, -(-f.numerator // f.denominator))


def span(a, b):
    return I(N(a).lo, N(b).hi)


def serieslog(a, b):
    # log(a/b), 1 <= a/b <= 2. 2 atanh(v), v <= 1/3.
    # Tail from exponent 51 <= 2*(1/3)^51 / (51*(1-1/9)) < 1/S.
    assert b <= a <= 2 * b
    u, v = ((a - b) * S // (a + b), -(-(a - b) * S // (a + b)))
    l, h = (u * u // S, -(-v * v // S))
    p, q = (0, 0)
    for j in range(49, 0, -2):
        p = S // j + l * p // S
        q = -(-S // j) - -h * q // S
    return I(2 * u * p // S, -(-2 * v * q // S) + 1)


LN2 = serieslog(2, 1)


@lru_cache(65536)
def log_point(n):
    j = n.bit_length() - S.bit_length()
    a, b = (n << max(-j, 0), S << max(j, 0))
    if a < b:
        a *= 2
        j -= 1
    return serieslog(a, b) + LN2 * j


def atan_recip(n):
    return sum(
        ((-1) ** i * N(1) / ((2 * i + 1) * n ** (2 * i + 1)) for i in range(20)), N(0)
    ) + I(0, 1)


PI = 16 * atan_recip(5) - 4 * atan_recip(239)
LOG2PI = (2 * PI).log()
