"""Direct integration at mean 26. No third-party packages required."""

from math import factorial

from bounds import I, N

if not __debug__:
    raise RuntimeError("Assertions required")


def inside(x, lo, hi):
    assert N(lo).hi < x.lo <= x.hi < N(hi).lo, (x, lo, hi)


def lt(x, y):
    assert x.hi < y.lo, (x, y)


def at26():
    mu = N(26)
    a0 = N(".07")
    b = N(".931") + N("2.53") * mu.sqrt()
    a = N(".02483") * b - N(".059")
    v = N(".9277") - N("3.6224") / (b - 2)
    alpha = N(1) / (N("1.1239") + N("1.1328") / (b - N("3.4")))
    center = mu + N(".43")
    # Integral primitives and the inverse distance from the center.

    def g(s):
        return (N(".5") - s) * (b + 2 * a / s)

    def inv(d):
        h = b / 2 - 2 * a - d
        return (h + (h * h + 4 * a * b).sqrt()) / (2 * b)

    def H(s, m):
        return m * (b + a / (s * s))

    inside(a, ".25", ".285")
    inside(b, "13", "14")
    lt(N(1), center - g(a0))
    inside(v, ".62153", ".62154")
    # Alternating Taylor bounds on exp(-1).
    expneg = sum(((-1) ** i * N(1) / factorial(i) for i in range(32)), N(0)) + I(0, 1)
    p = {26: N(1)}
    for _ in range(26):
        p[26] = p[26] * (mu * expneg)
    p[26] = p[26] / factorial(26)
    for k in range(26, 0, -1):
        p[k - 1] = p[k] * k / 26
    for k in range(27, 101):
        p[k] = p[k - 1] * 26 / k
    # All k>=100 follow by decreasing ratio.
    lt(p[100] * (80 * 101**3), N(1))
    adj = {}
    for k in range(100):
        m = p[k] * alpha
        l = inv(k + 1 - center if k >= 26 else center - k)
        h = inv(k - center if k > 26 else center - k - 1) if k != 26 else N(".5")
        if k == 26:
            # both halves meet at s=1/2, the right one is longer
            lt(l, inv(center - k))
        lt(l, h)
        if l.lo < N(".013").hi:
            lt(H(l, m), l)
        if k == 16:
            lt(H(l, m), N(1))
            lt(l, a0)
            lt(a0, h)
            lt(H(a0, m), v)
            adj[k] = v * (h - a0) - m * (g(a0) - g(h))
            print(
                "16: s range, H endpoints, H(.07), v",
                l,
                h,
                H(l, m),
                H(h, m),
                H(a0, m),
                v,
            )
        elif k == 35:
            lt(N(".013"), l)
            lt(v, H(h, m))
            lt(H(h, m), N(1))
            lt(N(1), H(l, m))
            root = (a * m / (1 - b * m)).sqrt()
            lt(l, root)
            lt(root, h)
            adj[k] = root - l - m * (g(l) - g(root))
            print("35: s range, H endpoints, crossing", l, h, H(l, m), H(h, m), root)
        else:
            lt(H(l, m), N(1))
            if h.hi >= a0.lo:
                lt(v, H(h, m))
    Z = alpha + adj[16] + adj[35]
    lt(Z, alpha)
    q = {k: (alpha * p[k] + adj[k]) / Z for k in adj}
    ratio = q[16] / p[16] / (q[35] / p[35])
    for k, change in adj.items():
        print(
            "k, p, q, signed change per trial, change per draw",
            k,
            p[k],
            q[k],
            change,
            q[k] - p[k],
        )
    print(
        "alpha, Z, odds inflation ppm, TV", alpha, Z, (ratio - 1) * 10**6, p[35] - q[35]
    )
    inside(adj[16] * 10**7, "2.85178670", "2.85178672")
    inside(-adj[35] * 10**7, "3.53234526", "3.53234528")
    inside((ratio - 1) * 10**6, "59.35172", "59.35173")
    inside(p[16], ".01064872089562", ".01064872089563")
    inside(q[16], ".01064907326984", ".01064907326985")
    inside(p[35], ".01652639014657", ".01652639014658")
    inside(q[35], ".01652595617332", ".01652595617334")
    inside((p[35] - q[35]) * 10**7, "4.33973249", "4.33973251")
    lt(N(0), adj[16])
    lt(N(0), -adj[35])
    gap = (10 * adj[16] - 9 * adj[35]) / Z
    print("mean shortfall", gap)
    inside(gap * 10**6, "7.43304530", "7.43304532")
    # Each of the two unnormalized masses may move by 1e-9.
    tol = I(-(10**15), 10**15)
    noisy = {k: (alpha * p[k] + adj[k] + tol) / p[k] for k in adj}
    ppm = (noisy[16] / noisy[35] - 1) * 10**6
    print("robust odds increase ppm", ppm)
    inside(ppm, "59.16", "59.55")
    # independent interior points, far from roundoff
    for u, k in [("-0.4299", 16), ("0.4317", 35)]:
        s = N(".5") - N(u.lstrip("-"))
        x = center + (-1 if k == 16 else 1) * g(s)
        t = H(s, p[k] * alpha)
        print("u, G, H", u, x, t)
        inside(x, k, k + 1)
        if k == 16:
            inside(x, "16.9951", "16.9952")
            lt(t, N(".620"))
            lt(N(".620"), v)
            lt(a0, s)
        else:
            inside(x, "35.9967", "35.9968")
            lt(N("1.003"), t)


if __name__ == "__main__":
    at26()
