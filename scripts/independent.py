"""Independent floating-point sanity checks. Requires NumPy and SciPy."""

import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.stats import poisson


def test_cells():
    mu = 26.0
    b = 0.931 + 2.53 * math.sqrt(mu)
    a = 0.02483 * b - 0.059
    M = 1.1239 + 1.1328 / (b - 3.4)
    v = 0.9277 - 3.6224 / (b - 2)

    def G(u):
        return (2 * a / (0.5 - abs(u)) + b) * u + mu + 0.43

    def edge(k):
        return brentq(lambda u: G(u) - k, -0.4999, 0.4999, xtol=1.0e-15)

    mass = []
    for j in (16, 35):
        p = poisson.pmf(j, mu)

        def actual(u, p=p):
            s = 0.5 - abs(u)
            return min(1.0, max(v if s >= 0.07 else 0.0, (a / s**2 + b) * p / M))

        x, y = edge(j), edge(j + 1)
        # Dense breakpoints prevent adaptive integration missing thin strips.
        val = quad(
            actual,
            x,
            y,
            epsabs=3.0e-15,
            epsrel=3.0e-14,
            limit=1024,
            points=[-0.43, 0.43, *np.linspace(x, y, 301)],
        )[0]
        print("quadrature", j, val - p / M)
        mass.append(val / p)
    ppm = 1e6 * (mass[0] / mass[1] - 1)
    print("quadrature odds ppm", ppm)
    assert abs(ppm - 59.351723519) < 1.0e-5


def test_means():
    # Invert G numerically by bisection using u, independently of verify.py.
    mu = np.linspace(41.0, 853.0, 200001)
    b = 0.931 + 2.53 * np.sqrt(mu)
    a = 0.02483 * b - 0.059
    M = 1.1239 + 1.1328 / (b - 3.4)
    k = np.rint(mu + 1.629636 * np.sqrt(mu) + 0.85578)
    low, high = np.zeros_like(mu), np.full_like(mu, 0.5)
    for _ in range(53):
        u = (low + high) / 2
        test = (2 * a / (0.5 - u) + b) * u + mu + 0.43 < k + 1
        low, high = np.where(test, u, low), np.where(test, high, u)
    excess = poisson.logpmf(k, mu) + np.log((a / (0.5 - low) ** 2 + b) / M)
    print("minimum sampled scaled log excess", np.min(excess * mu**2.5))
    assert np.all(excess * mu**2.5 > 0.04)


if __name__ == "__main__":
    test_cells()
    test_means()
