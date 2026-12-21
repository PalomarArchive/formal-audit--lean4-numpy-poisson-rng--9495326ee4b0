"""Independent floating-point stress checks of envelope inequalities.
No imports of the proof arithmetic. This is a diagnostic, not a certificate.
"""

import numpy as np
from scipy.optimize import differential_evolution
from scipy.special import gammaln


def test(y, shift, sign, offset, mode):
    t, s = y
    lam = 1 / t**2
    b = 0.931 + 2.53 / t
    a = 0.02483 * b - 0.059
    inv = 1.1239 + 1.1328 / (b - 3.4)
    v = 0.9277 - 3.6224 / (b - 2)
    k = lam + shift + sign * (0.5 - s) * (b + 2 * a / s) - offset
    if k < 0:
        return -1
    logh = np.log((b + a / s**2) / inv) - lam + k * np.log(lam) - gammaln(k + 1)
    if mode == "high":
        return logh
    if mode == "low":
        return np.log(v) - logh
    return logh - np.log(s)


def check():
    for c in (0.444989, 0.445, 0.455343):
        for sign, off, mode, box in [
            (1, 1, "high", [(0.12, 1 / np.sqrt(10)), (0.048, 0.085)]),
            (-1, 0, "high", [(0.01, 0.18), (0.076, 0.12)]),
            (-1, 1, "low", [(0.05, 0.31), (0.07, 0.085)]),
            (1, 1, "outer", [(0.01, 1 / np.sqrt(10)), (0.004, 0.013)]),
        ]:
            r = differential_evolution(
                lambda x, *args: -test(x, *args),
                box,
                args=(c, sign, off, mode),
                seed=330,
                polish=False,
                tol=1e-7,
                maxiter=150,
            )
            print(c, sign, off, mode, "log margin", r.fun)
            assert r.fun > 0


if __name__ == "__main__":
    check()
