# A classification of bias in the PTRS Poisson sampler

[Paper (PDF)](paper/poisson_ptrs.pdf) · [LaTeX](paper/poisson_ptrs.tex) · [Literature review](PRIOR_ART.md) · [Lean audit](results/lean.txt) · [All affected integer rates](data/integer_means.txt)

The candidate formula used by NumPy adds **0.43** to the rate. In Hörmann's parameter table the center shift is **0.445**. The number 0.43 also appears there as the half-width of the fast acceptance region. The distinction matters even with independent continuous uniforms and exact arithmetic.

At rate 26, the shortcut accepts some proposals for 16 that should fail. For 35 the required probability exceeds one on part of the bin. The two errors change the odds of 16 versus 35 by about 59.35 parts per million. Retrying cannot correct these odds.

## Results in the exact probability model

| Question | Result |
| --- | --- |
| When does the returned law differ from Poisson? | [783 intervals](data/components.csv) in the range of rates at least 10, containing 1,337 integers. Every rate from 39.417 through 854.020 is affected. |
| In which direction? | The mean is strictly lower at every affected rate and exact elsewhere. The last affected interval ends near 1584.3029680483. |
| How large is the worst error? | Maximum total variation lies between 7.48189 and 7.48190 times 10⁻⁷. The maximum mean shortfall lies between 8.73673 and 8.73675 times 10⁻⁶. |
| What fixes it? | Among center shifts in [0,1] the exact set is one closed interval with endpoints near 0.444988549622981 and 0.455343441719779. Theorem 3 characterizes each endpoint uniquely. The table's 0.445 works at every rate at least 10. |
| Does the bias survive mixing? | An exact gamma rate draw followed by this sampler gives a strictly lower mean for every nondegenerate negative binomial parameter pair. |

These bounds concern PTRS with the true Poisson mass function, real arithmetic and independent retries. The effect is small. At rate 26 the sum of a million independent outputs is about 7.43 counts low in expectation, compared with a target standard deviation near 5,099. The paper treats the printed Stirling approximation separately. Section 10 proves a conditional odds bound under an independent 53-bit input model with stated arithmetic errors. The global bounds do not describe every seeded implementation.

## Reproduce

Use Python 3.12, Bash and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). The proof calculations use Python's standard library and Lean's standard library. Assertions must be enabled. From the repository root run

```bash
JOBS=6 bash verify.sh
```

This regenerates the CSV and integer data, checks the independent enclosures, compares the generated Lean event file byte for byte, builds Lean and prints the axiom dependencies. Set JOBS to the number of workers for the primary root search. Use the following commands to run only the formalization.

```bash
lake build
lake env lean Audit.lean
```

The optional diagnostics were tested with NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0. Run `JOBS=6 bash verify.sh --extras` to include them. To build the paper run `pdflatex poisson_ptrs.tex` twice from the paper directory with an AMS LaTeX installation.

## How to check the evidence

- [cells.py](verification/cells.py) integrates the two exceptional bins at 26 and checks the remaining finite comparisons and the tail base case. [numerics.py](verification/numerics.py) verifies the rounding budget for those bins.
- [verify.py](verification/verify.py), [shifts.py](verification/shifts.py) and [thresholds.py](verification/thresholds.py) check the unbounded-rate arguments after the analytic reductions in the paper. [contacts.py](verification/contacts.py) independently solves a three-variable system at each critical shift as a numerical check.
- [atlas.py](verification/atlas.py) localizes possible failures and isolates roots with fixed-point intervals. [audit.py](verification/audit.py) reads the proposed brackets and independently proves the root count on the reduced domains with decimal intervals, a different variable and curvature bounds. It shares the mathematical localization. [extremes.py](verification/extremes.py) checks the uniform error bounds. Numerical optimization and sampling are outside these proofs.
- [witnesses.csv](data/witnesses.csv) gives the individual intervals by affected output count. Each pair of columns ending in `_lo` and `_hi` encloses one true endpoint. Intervals are open except at rate 10. [components.csv](data/components.csv) gives their union.
- [demo.py](verification/demo.py) reproduces the first proposal from `np.random.default_rng(3592692).poisson(26)` on NumPy 2.3.5. It confirms that exactly one pair was consumed. This is a trace of a decision. The integrated odds establish bias.

## What Lean checks

| File | Scope |
| --- | --- |
| [Integer](Poisson/Integer.lean) | Closed checks for the two violations at rate 26 and impossibility of a common rational multiplier under the relaxed bounds. |
| [Geometry](Poisson/Geometry.lean) | Closed rational obstruction at rate 26.01, comparison lemmas and floor interpolation for scaled integers. |
| [Order](Poisson/Order.lean), [Constants](Poisson/Constants.lean), [Bins](Poisson/Bins.lean) | Nonnegative scalar interface, parameters and whole-bin height comparisons with strict subintervals at rate 26.01. |
| [Law](Poisson/Law.lean), [Series](Poisson/Series.lean) | No common retry normalization under explicit area hypotheses. The series bracket follows from a bound on all partial sums and the supremum specification of the exponential. |
| [Sweep](Poisson/Sweep.lean), [Events](Poisson/Events.lean) | Kernel evaluation of the 3,340 encoded boundary events, checking order, active counts, components and integer totals. |

The formalization is partial. Lean does not instantiate the nonnegative real scalar or integral model, verify the analytic reductions and interval programs, derive the event data from real roots, or verify compiled C. The full theorem combines the mathematical arguments and computer-assisted certificates. The two proof calculations are separate implementations within this project. No independent human review is claimed.

No upstream code was changed. Replacing the additive shift would affect reproducible streams even where both samplers give the correct law.
