# Verification

Run from the repository root with Bash, Python 3.12 or later, and the [pinned Lean release](../lean-toolchain). The [Lake manifest](../lake-manifest.json) pins Mathlib v4.37.1 for Lebesgue integration. The cache command downloads precompiled dependencies. The core numerical checks require only the Python standard library. Comparator runs on Linux with bubblewrap and an unprivileged user.

## Formal proofs

```sh
lake exe cache get Mathlib.MeasureTheory.Integral.Bochner.Set Mathlib.MeasureTheory.Measure.Lebesgue.Basic
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

The deliberate proof holes in [Challenge](../Palomar/Challenge.lean) produce warnings. [Solution](../Palomar/Solution.lean) imports the proof library independently. The [audit](../scripts/Audit.lean) reads the proofs with `import all`, rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`, and prints the dependencies of the compared theorems. [Expected output](results/lean.txt)

[check_sync.py](../scripts/check_sync.py) checks the declarations against the configuration, metadata, audit and result tables. It compares the definitions and event blocks across the independent statement and library. Comparator checks equality of the elaborated statements and verifies the solution. The committed configuration enables NanoDa.

## Interval calculations

```sh
JOBS=6 bash scripts/check.sh
```

`JOBS` controls workers in the primary root search and defaults to one. The runner enables Python assertions and uses a fresh directory under `.lake/`. It compares deterministic outputs against [results/](results/) and the generated CSV and integer files against [data/](data/). An assertion failure, a program error or a difference fails the check. Leave Python optimization disabled when running programs individually.

| Program | Check | Expected output |
| --- | --- | --- |
| [cells.py](../scripts/cells.py) | Integrate the exceptional bins at 26, bound the remaining bins and check the base of the tail estimate. | [Cell areas](results/cells.txt) |
| [numerics.py](../scripts/numerics.py) | Bound arithmetic and log-test errors under the §10 model. | [Rounding bounds](results/numerics.txt) |
| [verify.py](../scripts/verify.py) | Check the witness margin, mode comparison and table-shift envelope with [fixed-point arithmetic](../scripts/bounds.py). | [Rectangle tests](results/verify.txt) |
| [shifts.py](../scripts/shifts.py) | Test the extreme admissible grid shifts and adjacent violations. | [Grid checks](results/shifts.txt) |
| [thresholds.py](../scripts/thresholds.py) | Isolate contacts and exclude competing bins by curvature. | [Endpoint bounds](results/thresholds.txt) |
| [atlas.py](../scripts/atlas.py) | Isolate roots, merge overlapping intervals and enumerate integer rates. | [Root summary](results/atlas.txt) |
| [audit.py](../scripts/audit.py) | Check the stored brackets using decimal intervals and derivatives in square-root rate. | [Union and overlaps](results/audit.txt) |
| [events.py](../scripts/events.py) | Check the conversion of brackets into the literal [Lean event file](../Poisson/Events.lean). | [Final state](results/events.txt) |
| [extremes.py](../scripts/extremes.py) | Bound normalized errors over active spans and at example rates. | [Extrema](results/extremes.txt) |

A printed decimal may be rounded for readability. The interval endpoints used in comparisons are retained internally. For the mathematical reductions behind each check, see the [result map](results.md).

### Event encoding

For a bracket $[a,b]$, let $n=\lfloor10^9a\rfloor$. The encoder checks $n\le10^9 a\le10^9 b\le n+2$. It records $4n+t$, with $t=0,1,2,3$ for loss start, loss end, gain start and gain end, respectively. The first event opens at rate 10. Later brackets must be disjoint and avoid integer boundaries. The sweep checks these conditions, rejects unmatched ends, records overlap limits and counts the integers crossed while active. The [Lean theorem](../Palomar/Solution.lean) is an equality of final states for this exact list.

## Optional diagnostics

Use a virtual environment with the [pinned diagnostic packages](../scripts/requirements-extras.txt).

```sh
python3 -m venv .lake/diagnostics
source .lake/diagnostics/bin/activate
python3 -m pip install -r scripts/requirements-extras.txt
JOBS=6 bash scripts/check.sh --extras
```

| Program | Diagnostic | Sample output |
| --- | --- | --- |
| [demo.py](../scripts/demo.py) | Replay the NumPy draw and compare generator states. | [Trace](results/demo.txt) |
| [independent.py](../scripts/independent.py) | Quadrature and a floating-point scan of the rounded witness. | [Numerical checks](results/independent.txt) |
| [recheck.py](../scripts/recheck.py) | Search for small margins by differential evolution. | [Margins](results/recheck.txt) |
| [contacts.py](../scripts/contacts.py) | Solve the contact equations directly in rate, coordinate and shift. | [Contacts](results/contacts.txt) |

These diagnostics test specific executions and numerical approximations. They do not establish the universal interval claims.

## Manuscript

With Tectonic and the AMS packages available, build [the source](paper/main.tex) into a separate directory.

```sh
mkdir -p .lake/paper
tectonic --keep-logs --outdir .lake/paper docs/paper/main.tex
python3 scripts/figure.py | diff -u docs/figures/bins.svg -
```

## Palomar

The [manual preflight workflow](../.github/workflows/palomar_preflight.yml) calls the pinned verifier for the selected commit. Its inputs include the responsible person's authorization relationship. It uses [Palomar/comparator.json](../Palomar/comparator.json) and [Palomar/formalization.yaml](../Palomar/formalization.yaml) relative to the repository root. The explicit event list makes the Challenge longer than the [preferred statement size](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#22-challenge-and-solution-modules). The local checks enforce the hard source limits. A hosted mechanical report applies only to the commit it checked.
