# Repository guide

[Overview](../README.md) · [Results and evidence](results.md) · [Prior work](prior-work.md) · [Verification](verification.md) · [Credits](CREDITS.md)

## Lean library

[Poisson.lean](../Poisson.lean) imports the proof library. The mathematical namespace is `PTRS`. The scalar argument and the finite boundary calculation use separate definitions.

| Module | Role |
| --- | --- |
| [Defs](../Poisson/Defs.lean) | Nonnegative fractions, scalar laws, parameters at 26 and 26.01, bins and heights. |
| [Real](../Poisson/Real.lean) | Scalar arithmetic on the nonnegative reals and Lebesgue integrals in the proposal coordinate. |
| [Order](../Poisson/Order.lean) | Order comparisons and impossibility of a common scale for opposite errors. |
| [Constants](../Poisson/Constants.lean) | Exact comparisons and monotonicity of the displacement and height. |
| [Integer](../Poisson/Integer.lean) | The rational witness at rate 26 and incompatible bounds on a multiplier. |
| [Bins](../Poisson/Bins.lean) | Whole-bin comparisons and strict subintervals at 26.01. |
| [Area](../Poisson/Area.lean) | Measurability of bins and heights, integrability and strict integral comparison. |
| [Law](../Poisson/Law.lean) | Area signs, proportionality and the vertical scaling obstruction. |
| [Series](../Poisson/Series.lean) | Partial-sum bounds and the supremum version of the area result. |
| [Geometry](../Poisson/Geometry.lean) | Cross products, clipping and interpolation of floors. |
| [Sweep](../Poisson/Sweep.lean) | Tagged events, accumulator state and concatenation rule. |
| [Events](../Poisson/Events.lean) | Kernel checks for consecutive blocks and their concatenation. |

## Statement and verification

| Path | Contents |
| --- | --- |
| [Palomar/Challenge.lean](../Palomar/Challenge.lean) | Definitions, statements and explicit input data using Std and Mathlib. |
| [Palomar/Solution.lean](../Palomar/Solution.lean) | Proofs in `PTRSCertificate` using the library. |
| [Comparator](../Palomar/comparator.json) and [metadata](../Palomar/formalization.yaml) | Compared names, permitted axioms, scope and manuscript alignment. |
| [scripts/Audit.lean](../scripts/Audit.lean) and [check_sync.py](../scripts/check_sync.py) | Axiom and consistency checks. |
| [scripts/check.sh](../scripts/check.sh) | Reproduction of the interval certificates and data. |
| [Lean CI](../.github/workflows/lean.yml) and [Palomar preflight](../.github/workflows/palomar_preflight.yml) | Build and reproduction jobs, and a separately dispatched mechanical check. |

## Manuscript and numerical record

The [manuscript](paper/main.pdf) is typeset from [main.tex](paper/main.tex). The [result map](results.md) links each claim to the supporting proof, calculation or experiment. [data/](data/) contains endpoint enclosures and integer rates. [results/](results/) contains the corresponding output transcripts. [figures/](figures/) contains the [acceptance plot](figures/bins.svg) drawn by [figure.py](../scripts/figure.py).
