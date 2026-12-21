"""Exhaustive verification of the intervals of biased rates. Python standard library."""

import csv
from functools import lru_cache
from itertools import pairwise
from pathlib import Path

from bounds import I, N, P, S, span
from verify import J, check, half, logheight, one, pars, repair, tmax, val, zero

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def local(t, s, side):
    A, B, M, v = pars(t)
    D = B + A / (s * s)
    z = side * (half - s) * (B + 2 * A / s) - N(".57") * t
    r = val(side * z)
    T = val(t)
    if type(t) == J:
        if side == 1:
            if r.lo > N("1.60").hi and r.hi < N("2.05").lo and T.lo > N(".024").hi:
                return t * 0 + 1, zero
        elif (
            r.lo > N("1.90").hi
            and r.hi < N("2.02").lo
            and T.lo > N(".12").hi
            and T.hi < N(".26").lo
        ):
            return t * 0 + 1, zero
    if val(1 + t * z).lo <= val(t * t).hi:
        raise ValueError
    if side == 1:
        return -logheight(t, z, D, M, "up"), zero
    return logheight(t, z, D, M, "lo") - v.log(), zero


def localize():
    X = I(0, tmax.hi)
    check(
        "right tail at 0.43",
        lambda t, s: repair(t, s, "tail", 1, N("-.57")),
        X,
        span(".004", ".013"),
    )
    check("localize loss", lambda t, s: local(t, s, 1), X, span(".013", ".5"))
    check("localize gain", lambda t, s: local(t, s, -1), X, span(".07", ".5"))


@lru_cache(None)
def logfac(k):
    return sum((N(i).log() for i in range(2, k + 1)), zero)


def evaluate(x, k, side, gate=False):
    # Endpoint test, parameterized directly by the Poisson rate x.
    b = N(".931") + N("2.53") * x.sqrt()
    a = N(".02483") * b - N(".059")
    h = b / 2 - 2 * a - side * (k + N(".57") - x)
    s = (h + (h * h + 4 * a * b).sqrt()) / (2 * b)
    if gate:
        return s - N(".07")
    M = N("1.1239") + N("1.1328") / (b - N("3.4"))
    f = ((b + a / (s * s)) / M).log() - x + k * x.log() - logfac(k)
    if side == -1:
        v = N(".9277") - N("3.6224") / (b - 2)
        f = v.log() - f
    return f


def limits(k, side):
    def rate(z):
        root = ((z * z + 4 * k).sqrt() - side * z) / 2
        return root * root

    if side == 1:
        a, b = rate(N("2.05")), rate(N("1.6"))
    else:
        a, b = rate(N("1.9")), rate(N("2.02"))
    return I(max(a.lo, 10 * S), b.hi)


def signof(f):
    return int(f.lo > 0) - int(f.hi < 0)


def isolate(domain, k, side, gate=False):
    """Cover domain by strict sign boxes and strict monotonicity boxes.
    A monotone box with opposite endpoint signs isolates one simple zero.
    """

    def f(x):
        return evaluate(x, k, side, gate)

    def sign(x):
        v = signof(f(P(x)))
        assert v, (x, k, side, gate)
        return v

    stack = [domain]
    roots = []
    start, finish = sign(domain.lo), sign(domain.hi)
    while stack:
        x = stack.pop()
        assert x.hi - x.lo > 1000, (x, k)
        try:
            j = f(J(x, one))
            if signof(j.v):
                continue
            m = x.mid()
            if signof(f(m) + j.x * (x - m)):
                continue
            if signof(j.x):
                a, b = x.lo, x.hi
                d = sign(a)
                if d == sign(b):
                    continue
                assert d == -signof(j.x)
                # Avoid interpreting a numerical root as an exact boundary.
                while b - a > 10**13:  # width <= 1e-11
                    mid = (a + b) // 2
                    if sign(mid) == d:
                        a = mid
                    else:
                        b = mid
                roots.append(I(a, b))
                continue
        except (ZeroDivisionError, ValueError):
            pass
        stack.extend(x.split())
    roots.sort(key=lambda r: r.lo)
    assert finish == (-1) ** len(roots) * start
    return start, finish, roots


def sweep(k, side):
    dom = limits(k, side)
    a, b, rs = isolate(dom, k, side)
    if side == 1:
        assert b < 0
        if k == 16:
            assert dom.lo == 10 * S and a > 0 and len(rs) == 1
            return [N(10), rs[0]]
        assert a < 0 and len(rs) in (0, 2), (k, a, b, len(rs))
        return rs
    c, d, gs = isolate(dom, k, side, True)
    assert a < 0 and len(rs) <= 1 and len(gs) <= 1, (k, a, b, c, d, rs, gs)
    if not rs or c < 0:
        return []
    assert len(gs) == 1
    low, high = rs[0], gs[0]
    if low.lo > high.hi:
        return []
    assert low.hi < high.lo
    return [low, high]


def decimal(n):
    return f"{n // S}.{n % S:024d}"


def write(name, rows):
    with open(name, "w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(("lower_lo", "lower_hi", "upper_lo", "upper_hi", "cause", "k"))
        for x, y, c, k in rows:
            w.writerow([decimal(v) for v in (x.lo, x.hi, y.lo, y.hi)] + [c, k])


def combine(rows):
    out = []
    for x, y, c, k in rows:
        if out and x.hi < out[-1][1].lo:
            if out[-1][1].hi < y.lo:
                out[-1] = (out[-1][0], y, "union", "")
        else:
            assert not out or x.lo > out[-1][1].hi
            out.append((x, y, "union", ""))
    return out


def compute(jobs):
    if jobs > 1:
        from multiprocessing import Pool

        with Pool(jobs) as p:
            return p.starmap(sweep, tasks())
    return [sweep(k, sg) for k, sg in tasks()]


def tasks():
    return [(k, 1) for k in range(16, 1824)] + [(k, -1) for k in range(7, 71)]


def main(jobs, dest):
    ans = compute(jobs)
    rows = []
    for (k, side), r in zip(tasks(), ans):
        if r:
            assert r[0].hi < r[1].lo
            rows.append((*r, "loss" if side == 1 else "gain", k))
    for c in ["loss", "gain"]:
        ks = [k for a, b, t, k in rows if t == c]
        print(c, len(ks), ks[0], ks[-1])
        assert ks == list(range(16, 1651) if c == "loss" else range(9, 44))
    rows.sort(key=lambda p: p[0].lo)
    eps = sorted([x for row in rows for x in row[:2]], key=lambda x: x.lo)
    assert all(a.hi < b.lo for a, b in pairwise(eps))
    assert all(x.hi - x.lo <= 10**13 for x in eps)
    assert all(
        x.hi // S == x.lo // S and (x.lo == 10 * S or x.lo % S != 0) for x in eps
    )
    print(
        "Minimum endpoint separation >",
        min(b.lo - a.hi for a, b in pairwise(eps)) / S,
    )
    dest.mkdir(parents=True, exist_ok=True)
    write(dest / "witnesses.csv", rows)
    both = combine(rows)
    write(dest / "components.csv", both)

    def summary(group):
        merged = combine(group)
        length = sum((y - x for x, y, _, _ in merged), zero)
        integers = [
            i
            for x, y, _, _ in merged
            for i in range((x.hi + S - 1) // S, y.lo // S + 1)
        ]
        longest = max(merged, key=lambda row: row[1].lo - row[0].hi)
        print(
            "groups",
            len(merged),
            "length",
            length,
            "integers",
            len(integers),
            "last",
            integers[-1],
        )
        print("longest", longest, "last", merged[-1])
        return integers

    loss = summary([r for r in rows if r[2] == "loss"])
    gain = summary([r for r in rows if r[2] == "gain"])
    print("gain integers", gain)
    allint = summary(rows)
    assert (
        len(both) == 783
        and len(allint) == 1337
        and loss == allint
        and gain == [26, 32, 45]
    )
    assert allint[-1] == 1554
    (dest / "integer_means.txt").write_text("".join(f"{x}\n" for x in allint))


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("-j", type=int, default=1)
    ap.add_argument("--only", choices=["local", "roots"])
    ap.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parents[1] / ".lake" / "atlas",
    )
    args = ap.parse_args()
    if args.only != "roots":
        localize()
    if args.only != "local":
        main(args.j, args.output)
