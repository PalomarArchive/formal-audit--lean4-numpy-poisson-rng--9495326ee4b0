"""Independent numerical check of the two contacts. Uses mpmath, no certificate code.
Solve directly in (lambda, u, shift) by zeroing the displacement, height
error and a two-by-two Jacobian determinant, without inverting the transform.
"""

import mpmath as mp

mp.mp.dps = 75
R = mp.mpf


def solve(k, side, start, lo, hi):
    def edge(lam, u, c):
        s = R(".5") - side * u
        b = R(".931") + R("2.53") * mp.sqrt(lam)
        a = R(".02483") * b - R(".059")
        M = R("1.1239") + R("1.1328") / (b - R("3.4"))
        prob = mp.exp(-lam) * lam**k / mp.factorial(k)
        G = lam + c + u * (2 * a / s + b)
        H = prob * (b + a / s**2) / M
        return G - k - int(side > 0), H - 1

    def eq(lam, u, c):
        def der(i, j):
            return mp.diff(lambda m, w: edge(m, w, c)[i], (lam, u), j)

        det = der(0, (1, 0)) * der(1, (0, 1)) - der(0, (0, 1)) * der(1, (1, 0))
        return *edge(lam, u, c), det

    lam, u, c = mp.findroot(eq, tuple(map(R, start)), tol=R("1e-65"))
    assert R(lo) < c < R(hi)
    assert max(map(abs, eq(lam, u, c))) < R("1e-58")
    print(k, "rate", mp.nstr(lam, 40), "u", mp.nstr(u, 40), "shift", mp.nstr(c, 40))


solve(
    33,
    1,
    ("24.13", ".435", ".445"),
    ".4449885496229810250270783",
    ".4449885496229810250270785",
)
solve(
    327,
    -1,
    ("357.16", "-.41", ".455"),
    ".4553434417197787394310636",
    ".4553434417197787394310638",
)
