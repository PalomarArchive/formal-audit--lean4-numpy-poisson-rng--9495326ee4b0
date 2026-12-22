"""Check the statement, audit coverage, manuscript links and result index."""

import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def read(path):
    return (root / path).read_text(encoding="utf-8")


def require(test, message):
    if not test:
        raise SystemExit(message)


config = json.loads(read("Palomar/comparator.json"))
names = config["theorem_names"]
challenge = read("Palomar/Challenge.lean")
solution = read("Palomar/Solution.lean")
audit = read("scripts/Audit.lean")
require(len(names) == len(set(names)), "Repeated Comparator theorem")
require(
    len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024,
    "Challenge exceeds the Palomar source limits",
)
require(
    re.findall(r"^(?:public )?import (.*)$", challenge, re.MULTILINE)
    == [
        "Std",
        "Mathlib.MeasureTheory.Integral.Bochner.Set",
        "Mathlib.MeasureTheory.Measure.Lebesgue.Basic",
    ],
    "Check the Challenge imports",
)


def signatures(source):
    return re.findall(
        r"^theorem (\w+)(.*?)(?= :=(?: by sorry|\n  PTRS\.))",
        source,
        re.MULTILINE | re.DOTALL,
    )


statements = signatures(challenge)
require(statements == signatures(solution), "Challenge and Solution signatures differ")
require(
    ["PTRSCertificate." + name for name, _ in statements] == names,
    "Comparator and Challenge theorem lists differ",
)
require(
    re.findall(r"^      lean: (\S+)$", read("Palomar/formalization.yaml"), re.MULTILINE)
    == names,
    "Check the metadata alignment",
)
require(
    re.findall(r"``(PTRSCertificate\.\w+)", audit) == names,
    "Check the audit theorem list",
)
require(
    read("docs/results/lean.txt").splitlines()
    and [line.split()[0] for line in read("docs/results/lean.txt").splitlines()]
    == names,
    "Check the axiom report",
)
for path in ("README.md", "docs/results.md"):
    index = read(path)
    for name, _ in statements:
        require(f"`{name}`" in index, f"Missing {name} in {path}")

modules = {"Poisson", "Palomar.Solution"}
for path in (root / "Poisson").rglob("*.lean"):
    modules.add(".".join(path.relative_to(root).with_suffix("").parts))
require(
    set(re.findall(r"^import all (\S+)$", audit, re.MULTILINE)) == modules,
    "Import every proof module in scripts/Audit.lean",
)

for path in ("Poisson/Defs.lean", "Poisson/Real.lean"):
    defs = read(path).split("@[expose] public section", 1)[1].strip()
    require(defs in challenge, f"Check the shared definitions against {path}")
sweep = (
    read("Poisson/Sweep.lean")
    .split("namespace PTRS.Sweep", 1)[1]
    .split("theorem run_append")[0]
)
require(sweep.strip() in challenge, "Check the sweep definitions")


def event_blocks(source):
    parts = re.findall(
        r"^def (part\d+) : List Nat := \[([^\]]+)\]", source, re.MULTILINE
    )
    return [(name, values.split()) for name, values in parts]


events = read("Poisson/Events.lean")
require(
    event_blocks(challenge) == event_blocks(events), "Check the Challenge event codes"
)
stream = events[events.index("def stream") : events.index("theorem atlas_sweep")]
require(stream.strip() in challenge, "Check the order of the boundary blocks")
for doc in [root / "README.md", *(root / "docs").rglob("*.md")]:
    for link in re.findall(r"\]\(([^)]+)\)", doc.read_text(encoding="utf-8")):
        if "://" not in link and not link.startswith("#"):
            require(
                (doc.parent / link.split("#")[0]).exists(),
                f"Missing {link} in {doc.name}",
            )
print("Statement, audit, event and documentation checks passed.")
