"""Lossless for the ordering and integer tests. Build or compare the Lean event file."""

import csv
import sys
from decimal import Decimal, getcontext
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

base = Path(__file__).resolve().parent.parent
scale = 10**9
getcontext().prec = 42
events = []
for r in csv.DictReader((base / "docs/data/witnesses.csv").open()):
    for end, tag in [("lower", 0), ("upper", 1)]:
        lo = Decimal(r[end + "_lo"]) * scale
        hi = Decimal(r[end + "_hi"]) * scale
        n = int(lo)
        assert n <= lo <= hi <= n + 2
        events.append(4 * n + tag + 2 * (r["cause"] == "gain"))
events.sort()
assert len(events) == 3340
lines = [
    "module",
    "",
    "public import Poisson.Sweep",
    "",
    "@[expose] public section",
    "",
    "/-! Boundary ticks and sweep states for the rate atlas. -/",
    "namespace PTRS.Sweep",
    "set_option maxRecDepth 16384",
    "set_option maxHeartbeats 8000000",
    "",
]
step = 40
names = []
z = [0] * 8 + [False, True]


def state(z):
    return "⟨" + ", ".join(str(n).lower() for n in z) + "⟩"


for i in range(0, len(events), step):
    chunk = events[i : i + step]
    nm = f"part{i // step}"
    names.append(nm)
    start = state(z)
    for e in chunk:
        n, op = divmod(e, 4)
        last, l, g, u, v, comp, integers, fin, triple, ok = z
        seen = n // scale - last // scale if l + g else 0
        comp += int(l + g == 0)
        l += int(op == 0) - int(op == 1)
        g += int(op == 2) - int(op == 3)
        z = [
            n,
            l,
            g,
            u + int(op == 0),
            v + int(op == 2),
            comp,
            integers + seen + int(last == 0),
            10 if not last else (n // scale if seen else fin),
            triple or l + g == 3,
            True,
        ]
    lines += [
        "def " + nm + " : List Nat := [",
        ",\n".join(
            "  " + ", ".join(map(str, chunk[j : j + 5]))
            for j in range(0, len(chunk), 5)
        )
        + "]",
        "theorem check_" + nm + " : run " + start + " " + nm + " =",
        "    " + state(z) + " := by decide +kernel",
        "",
    ]
lines += [
    "def stream : List Nat :=\n  "
    + " ++\n  ".join(" ++ ".join(names[j : j + 8]) for j in range(0, len(names), 8)),
    "theorem atlas_sweep : run {} stream =",
    "    " + state(z) + " := by",
    "  unfold stream",
]
lines += ["  rw [run_append]" for _ in names[:-1]]
lines += ["  rw [check_" + nm + "]" for nm in names]
lines += ["end PTRS.Sweep", ""]
path = base / "Poisson/Events.lean"
out = "\n".join(lines)
if "--write" in sys.argv:
    path.write_text(out)
else:
    assert path.read_text() == out
print("Checked event packing", z)
