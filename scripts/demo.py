"""A real Generator.poisson call whose first proposal the full test rejects."""

from math import exp, floor, lgamma, log, sqrt

import numpy as np

seed = 3592692
mu = 26
rng = np.random.default_rng(seed)
initial = rng.bit_generator.state
u, v = rng.random(2)
u -= 0.5
s = 0.5 - abs(u)
b = 0.931 + 2.53 * sqrt(mu)
a = -0.059 + 0.02483 * b
M = 1.1239 + 1.1328 / (b - 3.4)
vr = 0.9277 - 3.6224 / (b - 2)
g = (2 * a / s + b) * u + mu
k = floor(g + 0.43)
h = (a / s**2 + b) / M * exp(-mu + k * log(mu) - lgamma(k + 1))
print("NumPy", np.__version__, type(rng.bit_generator).__name__)
print("u, s, v, G, H, v_r", u, s, v, g + 0.43, h, vr)
assert s >= 0.07 and k == 16 and h < v < vr
assert floor(g + 0.445) == 17
actual = np.random.default_rng(seed)
assert actual.bit_generator.state == initial
draw = actual.poisson(mu)
print("Generator.poisson(26)", draw)
assert draw == 16 and actual.bit_generator.state == rng.bit_generator.state
print("First pair consumed. Shortcut accepts 16. Full test rejects 16.")
