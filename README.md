# A small bias in NumPy's Poisson sampler

[![Lean Action CI](https://github.com/formal-audit/lean4-numpy-poisson-rng/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/formal-audit/lean4-numpy-poisson-rng/actions/workflows/lean.yml?query=branch%3Amain)

At some rates, the [algorithm behind NumPy 2.5.4's `Generator.poisson`](https://github.com/numpy/numpy/blob/v2.5.4/numpy/random/src/distributions/distributions.c#L570-L610) produces a mean slightly below the requested value. For `rng.poisson(26)`, the expected sum of a million draws falls short by about **7.43** even with independent continuous uniforms and exact arithmetic.

The discrepancy shows up in a [reproducible call](scripts/demo.py). In NumPy 2.3.5, `np.random.default_rng(3592692).poisson(26)` returns 16. The shortcut accepts the first proposal even though the full test would reject it. Over all proposals at this rate, the sampler accepts **16 too often** and **35 too rarely**. In the exact model, this raises the [odds of 16 versus 35](docs/results.md#theorem-1-at-rate-26) by about **59.35 parts per million**.

The difference comes from a constant in the PTRS algorithm. Hörmann's parameter table puts the center at $\lambda+0.445$ and gives the shortcut a half-width of $0.43$. The printed pseudocode and [NumPy's implementation](https://github.com/numpy/numpy/blob/v2.5.4/numpy/random/src/distributions/distributions.c#L590) use $0.43$ for both. Keeping the width and using **0.445 for the center shift** gives the Poisson law for every $\lambda\ge10$ in the exact model.

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX](docs/paper/main.tex) · [Results and evidence](docs/results.md) · [Prior work](docs/prior-work.md) · [Affected integer rates](docs/data/integer_means.txt)

![At rate 26, the shortcut raises the height in bin 16 and the unit cap lowers it in bin 35.](docs/figures/bins.svg)

*The dark curve gives the prescribed acceptance height. The shaded regions show the extra area at 16 and the missing area at 35. The vertical segments mark the [rational test points](Poisson/Integer.lean). Each panel zooms in on the affected part of its bin.*

## Definitions

PTRS is transformed rejection with a squeeze. Draw $u$ uniformly on $(-1/2,1/2)$ and an independent $V$ uniformly on $(0,1)$. Put $s=1/2-|u|$. For the [parameters](docs/results.md#proposal-and-acceptance) $a,b,M,v$, the candidate and prescribed height are

$$
k=\left\lfloor\lambda+c+u(2a/s+b)\right\rfloor,\qquad
H=\frac{p_k}{M}\left(b+\frac{a}{s^2}\right),\qquad
p_k=e^{-\lambda}\frac{\lambda^k}{k!}.
$$

Reject negative candidates. For $s\ge0.07$ the shortcut accepts $V\le v$. For $s<0.013$ the outer test rejects $V>s$. Elsewhere the decision uses $V\le H$. The area accepted in bin $k$ is $A_k$. Independent retries return $k$ with probability $A_k/\sum_j A_j$.

## Results

The manuscript combines analytic arguments with reproducible interval calculations. **Lean verifies part of the argument.** The [Challenge](Palomar/Challenge.lean) states the formal results and the [Solution](Palomar/Solution.lean) proves them. At rate $26.01$, Lean checks the inequalities between Lebesgue integrals for every $E$ in the exponential bracket. The target-mass conclusion assumes the ideal bin identities. The global classification and floating-point analysis are outside Lean.

| Manuscript result | Conclusion | Evidence |
| --- | --- | --- |
| Bias at 26 | Total variation is between $4.33973249$ and $4.33973251$ times $10^{-7}$. The mean shortfall is about $7.43305\cdot10^{-6}$. | [Bin integrals](docs/results/cells.txt) |
| Failure set for $c=0.43$ | The union has 783 components containing 1,337 integers. It contains $[39.417,854.020]$ and ends near $1584.3029680483$. The last affected integer is 1554. | [Union](docs/data/components.csv), [individual bins](docs/data/witnesses.csv), [root audit](docs/results/audit.txt) |
| Direction and magnitude | The mean is strictly lower exactly on that union. Maximum total variation lies in $(7.48189,7.48190)\cdot10^{-7}$ and maximum mean shortfall in $(8.73673,8.73675)\cdot10^{-6}$. | [Uniform bounds](docs/results/extremes.txt) |
| Admissible shifts | Universal exactness in $[0,1]$ holds on a closed interval with endpoints near $0.444988549622981$ and $0.455343441719779$. On the millionth grid the allowed numerators are $444989$ through $455343$. | [Grid](docs/results/shifts.txt), [endpoint brackets](docs/results/thresholds.txt) |
| Mixtures | Exact gamma mixing gives a strictly lower negative binomial mean for every $n>0$ and $0<p<1$, assuming exact Poisson sampling below rate 10. | [Conditioning argument](docs/results.md#mixtures-and-finite-precision) |
| Approximation and machine inputs | The printed Stirling approximation has a separate tail error. At 26, independent 53-bit inputs and the stated arithmetic bounds give odds inflation between 59 and 60 parts per million. | [Arithmetic bounds](docs/results/numerics.txt), [seeded example](docs/results/demo.txt) |

### Lean declarations

The names below belong to `PTRSCertificate`. [Formal hypotheses and source map](docs/results.md#lean-statements) · [Axiom audit](docs/results/lean.txt)

| Declaration | Statement |
| --- | --- |
| `integer_witness`, `no_rational_scale` | Rational inequalities at 26 place the samples in their bins and exclude every nonnegative rational multiplier. |
| `root_correct`, `obstruction_arithmetic`, `no_vertical_repair` | At $26.01=5.1^2$ the shortcut and cap impose incompatible restrictions on any positive multiplier. |
| `low_ok`, `low_strict`, `high_ok`, `high_strict` | Given the exponential bracket, the height errors have fixed signs throughout their bins and strict signs on explicit subintervals. |
| `heights_integrable` | The prescribed and accepted heights are Lebesgue integrable in bins 16 and 35. |
| `area_signs`, `no_common_scale`, `wrong_returned_law` | Clipping increases the integral at 16 and decreases it at 35. With the ideal integral identities, no common scale matches both target masses. |
| `series_le_hi`, `exp_box_of_series`, `wrong_law_of_series` | Bounds on partial sums from order 64 imply the bracket under a supremum hypothesis and yield the conditional odds obstruction. |
| `no_loss`, `no_gain`, `floor_between`, `interpolated_height` | Clipping comparisons and interpolation of admissible heights for shifts on a common grid. |
| `atlas_sweep` | The listed event codes pass the order and overlap tests and give the reported component and integer totals. |

## Proof outline

1. Compare the [heights in bins 16 and 35](Poisson/Bins.lean). In each bin the derivative decreases with $s$. The endpoint bounds rule out an error in the opposite direction.
2. [Prove integrability](Poisson/Area.lean) from measurability and bounds on each bin. The strict inequalities hold on intervals of positive length, so the accepted integrals would require a [common multiplier](Poisson/Law.lean) both above and below one.
3. Use the [valid table shift](scripts/verify.py) to locate possible errors near bin edges. Consecutive Poisson probabilities determine their signs. [Isolate the roots](scripts/atlas.py), [check them by curvature](scripts/audit.py) and [sweep the encoded boundaries](Poisson/Sweep.lean).
4. For other shifts, interpolation reduces the problem to endpoint checks. The limiting contacts occur in [bins 33 and 327](scripts/thresholds.py).

## Prior work

[Hörmann's preprint](https://research.wu.ac.at/ws/portalfiles/portal/18953249/document.pdf#page=7) gives the table shift and uses it in PTRD. [SGCL](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/docs/sgcl/math/random/next_poisson.md#L40-L44) identifies both local violations and adopts $0.445$ for PTRS. Its [test notes](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/tests/math/random.cpp#L462-L472) discuss mass distortion. The manuscript proves the returned-odds obstruction and classifies the rates and shifts. For example, rate $10.5$ lies in a gap between failures. [Literature, code and formal precedents](docs/prior-work.md)

## Verification

The proofs use Lean 4.37.1 and Mathlib v4.37.1. The certificate programs use the Python standard library. Run from the repository root. [Verification guide](docs/verification.md)

```sh
lake exe cache get Mathlib.MeasureTheory.Integral.Bochner.Set Mathlib.MeasureTheory.Measure.Lebesgue.Basic
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
Poisson/  scalar model, bin inequalities, series, area comparison and event sweep
Palomar/  Challenge, Solution, Comparator configuration and metadata
docs/     manuscript, figure, result map, rate data, prior work and verification guide
scripts/  axiom audit, interval computations, reproducibility checks and diagnostics
```

[Library entry point](Poisson.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits and review](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
