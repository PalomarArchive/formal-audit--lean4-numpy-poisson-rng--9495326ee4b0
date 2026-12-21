"""Error budgets for two cells at mean 26. See the sampling model in the note."""

from bounds import I, N, S, span

if not __debug__:
    raise RuntimeError("Assertions required")
one = N(1)
eta = span("0.999999999999999", "1.000000000000001")


def rd(x):
    return eta * x


def c(d):
    return rd(N(d))


def ln(x):
    return x.log() + span("-.00000000000001", ".00000000000001")


def close(x, y, eps):
    assert (x - y).mag() < N(eps).lo, (x - y, eps)


def loggamma(x):
    coef = [
        c(d)
        for d in (
            "8.333333333333333e-02",
            "-2.777777777777778e-03",
            "7.936507936507937e-04",
            "-5.952380952380952e-04",
            "8.417508417508418e-04",
            "-1.917526917526918e-03",
            "6.410256410256410e-03",
            "-2.955065359477124e-02",
            "1.796443723688307e-01",
            "-1.39243221690590e+00",
        )
    ]
    r = rd(one / x)
    x2 = rd(r * r)
    p = coef[-1]
    for a in coef[-2::-1]:
        p = rd(rd(p * x2) + a)
    r = rd(rd(p / x) + rd(c("1.8378770664093453") * N(".5")))
    return rd(rd(r + rd((x - N(".5")) * ln(x))) - x)


def check():
    mu = N(26)
    b = N(".931") + N("2.53") * mu.sqrt()
    a = N(".02483") * b - N(".059")
    M = N("1.1239") + N("1.1328") / (b - N("3.4"))
    v = N(".9277") - N("3.6224") / (b - 2)
    bh = rd(c(".931") + rd(c("2.53") * rd(mu.sqrt())))
    ah = rd(rd(c(".02483") * bh) - c(".059"))
    Mh = rd(c("1.1239") + rd(c("1.1328") / rd(bh - c("3.4"))))
    vh = rd(c(".9277") - rd(c("3.6224") / rd(bh - 2)))
    close(vh, v, "1e-12")
    close(c(".07"), N(".07"), "1e-13")
    close(c(".013"), N(".013"), "1e-13")
    # Ratio for a positive sum lies between its summands' ratios.

    def hull(x, y):
        return I(min(x.lo, y.lo), max(x.hi, y.hi))

    # (2a/s+b)u, the factor 2 is exact
    R = rd(rd(hull(rd(ah / a), bh / b)))
    # Ghat = (G - 26.43)*R*e1*e2 + 26*e1*e2 + .43*e3*e2
    close(rd(rd(R)), one, "1e-13")
    offset = rd(rd(26 - N("26.43") * R) + c(".43"))
    close(offset, N(0), "1e-11")
    RD = rd(hull(rd(ah / a / eta), bh / b))
    close(RD, one, "1e-12")
    for k in (16, 35):
        rhs = rd(rd(rd(k * ln(mu)) - mu) - loggamma(N(k + 1)))
        ref = k * mu.log() - mu - sum((N(j).log() for j in range(1, k + 1)), N(0))
        # log V + log M - log D, with D = b + a/s^2
        # On both cells, log V in [-37,0] for V>0, 0 < log D < 6.
        r = span(-37, 0)
        logerr = ln(Mh) - M.log() - ln(RD) + ln(one)
        first_round = (eta - 1) * (r + ln(one) + ln(Mh))
        second_round = (eta - 1) * (rd(r + ln(one) + ln(Mh)) - span(0, 6) - ln(RD))
        err = rhs - ref - logerr - first_round - second_round
        print("k, absolute log-test error bound", k, err.mag() / S)
        assert err.mag() < N("1e-10").lo
    print("All numerical bounds passed.")


if __name__ == "__main__":
    check()
