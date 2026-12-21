"""Rigorous global upper bounds and near-attaining witnesses for TV and mean."""

from audit import B, D, b1, const, f, hull, lf, rows

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exp(x):
    return hull(x.l.exp(), x.h.exp())


def pmass(lam, k):
    return exp(k * lam.log() - lam - lf(k))


def bin_error(x, k, side):
    # x is the square root of the rate. f returns the endpoint log violation.
    l, r = B(x.l), B(x.h)
    mid = B((x.l + x.h) / 2)
    sl = f(l, k, side)
    sr = f(r, k, side)
    p1 = pmass(l.sq(), k)
    p2 = pmass(r.sq(), k)
    assert x.sq().h < k if side == 1 else x.sq().l > k
    p = B(min(p1.l, p2.l), max(p1.h, p2.h))
    s = B(min(sl[1].l, sr[1].l), max(sl[1].h, sr[1].h)) + B(".07")
    b = b1 * x + const(".931")
    a = b * const(".02483") - const(".059")
    assert s.l > D(".013")
    if side == 1:
        fm, _, d, _ = f(mid, k, side)
        line = fm + d * (x - mid)
        peak = fm + d.sq() / 4
        lower = min(sl[0].l, sr[0].l)
        F = B(max(D(0), lower), max(D(0), min(line.h, peak.h)))
    else:
        F = B(max(D(0), sl[0].l), max(D(0), sr[0].h))
    scale = 1 + b * s.sq() / a
    z = (1 + scale * (exp(-side * F) - 1)).sqrt()
    if side == 1:
        # Loss occurs only after the crossing and cannot occupy the entire
        # bin. Verified by H < 1 at the other end via shift agreement.
        d = (1 - z).sq()
    else:
        h = s / B(".07")

        def g(u, w):
            u = B(max(u, D(1)))
            w = B(max(w, D(1)))
            return (u - 1).sq() - B(max((u - w).l, D(0)), max((u - w).h, D(0))).sq() / w

        d = B(g(z.l, h.l).l, g(z.h, h.h).h)
    return p, p * a * d / s


def bound(X, active):
    total = B(0)
    gains = B(0)
    losses = B(0)
    x = X.sqrt()
    for k, side in active:
        p, d = bin_error(x, k, side)
        if side == 1:
            total += (k - X) * d
            losses += d
        else:
            total += (X - k) * d
            gains += d
    den = 1 + gains - losses
    tv = (1 - p) * d / den if len(active) == 1 else B(0, max(gains.h, losses.h)) / den
    return tv, total / den


def run():
    ev = []
    for row in rows():
        key = (int(row["k"]), 1 if row["cause"] == "loss" else -1)
        for tag, start in [("lower", True), ("upper", False)]:
            ev.append((D(row[tag + "_lo"]), D(row[tag + "_hi"]), start, key))
    active = set()
    boxes = []
    prev = D(10)
    for lo, hi, start, key in sorted(ev):
        if active:
            boxes.append((B(prev, hi), tuple(active), 0))
        if start:
            active.add(key)
        else:
            active.remove(key)
        prev = lo
    assert not active
    n = 0
    depth = 0
    while boxes:
        x, act, j = boxes.pop()
        assert j < 45, (x, act)
        try:
            tv, mean = bound(x, act)
            if tv.h < D("7.48190e-7") and mean.h < D("8.73675e-6"):
                n += 1
                depth = max(j, depth)
                continue
        except AssertionError:
            pass
        boxes.extend((y, act, j + 1) for y in x.split())
    print("Global TV < 7.48190e-7, shortfall < 8.73675e-6", n, depth)
    for w in ["14.879749", "28.434728"]:
        active = []
        for r in rows():
            if D(r["lower_hi"]) < D(w) < D(r["upper_lo"]):
                active.append((int(r["k"]), 1 if r["cause"] == "loss" else -1))
            else:
                assert D(w) < D(r["lower_lo"]) or D(w) > D(r["upper_hi"])
        tv, mean = bound(B(w), active)
        print(w, active, tv if len(active) == 1 else "mixed", mean)
        if w == "14.879749":
            assert tv.l > D("7.48189e-7")
        else:
            assert mean.l > D("8.73673e-6")


if __name__ == "__main__":
    run()
