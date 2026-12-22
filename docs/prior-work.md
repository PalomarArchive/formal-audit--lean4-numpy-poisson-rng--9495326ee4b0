# Prior work on PTRS and Poisson sampling

[Results and scope](results.md) · [Manuscript, §12](paper/main.pdf#page=12) · [Source comparison](#candidate-formulas-in-source-code)

**Search date 21 December 2026.** The shift $0.445$, the discrepancy in the printed recipe, both kinds of local error and numerical evidence that the discrepancy moves mass all have precedents. The closest is [SGCL](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/docs/sgcl/math/random/next_poisson.md#L40-L44). The search found no earlier proof of the positive-bin odds inequality, the complete set of affected rates, the uniform error enclosures or the sharp interval of admissible shifts. This is a search finding, with the limitations below.

## How the constants entered the algorithm

| Source | Construction and evidence |
| --- | --- |
| [Atkinson, 1979](https://doi.org/10.2307/2346807) | Compares ways to generate Poisson counts, including search and rejection. The problem of efficient sampling at large means predates PTRS. |
| [Ahrens and Dieter, 1982](https://doi.org/10.1145/355993.355997) | Algorithm PD starts from a modified normal proposal at means at least 10 and uses inversion below that threshold. It has a different proposal and correction. |
| [Devroye, 1986, Chapter II §3](https://luc.devroye.org/LucDevroye-NonUniformRandomVariateGeneration-10.1007_978-1-4613-8643-8-1986.pdf#page=54) | Rejection sampling needs a dominating function. A squeeze saves an evaluation only where the squeeze is bounded by the target. These are the inequalities tested here. |
| [Hörmann, April 1992, WU Preprint 2](https://research.wu.ac.at/ws/portalfiles/portal/18953249/document.pdf#page=7) | Table 1 on printed p. 5 gives center $\mu+0.445$ and shortcut half-width $0.43$. PTRD on p. 6 adds $0.445$ in both branches. [PTRS Step 1 on p. 7](https://research.wu.ac.at/ws/portalfiles/portal/18953249/document.pdf#page=9) adds $0.43$. Step 2 rejects negative candidates. Table 2 reports empirical comparisons. |
| [Hörmann, December 1992, WU Preprint 4](https://doi.org/10.57938/521e116d-f596-401d-91ae-6c3cdd62902b) | In the [text](https://research.wu.ac.at/ws/portalfiles/portal/18961672/document.pdf), §2 describes the rectangle for the squeeze. Table 2 separates the center and half-width again. The finite numerical tests and §4.2 discussion of exactness under ideal inputs explain the intended design. |
| [Hörmann, 1993, Insurance: Mathematics and Economics 12, 39–45](https://doi.org/10.1016/0167-6687(93)90997-4) | The journal version prints $0.43$ in PTRS Step 1 on p. 43. Its practical accuracy discussion recognizes the factorial approximation. The manuscript follows the preprint and NumPy on zero. Both outcomes in the odds test are positive. |
| [Hörmann and Derflinger, 1994](https://research.wu.ac.at/ws/portalfiles/portal/19844793/document.pdf) | Transformed rejection relates a proposal map to a density through its Jacobian. At issue here is whether the chosen map satisfies the required height bounds. |
| [NIST DLMF §5.11(i) and (ii)](https://dlmf.nist.gov/5.11) | The logarithmic Stirling expansion and signed remainder control the separate error from approximating the factorial. They support the interval bounds in §§3, 4 and 12. |

### What a comparison can miss

A reference implementation that removes the squeeze and computes the probabilities recursively may still use the same transformation. If both implementations draw the vertical coordinate in the unit interval, both silently replace any height above one by one. At the powers of ten tested in Hörmann's comparison, the [gain intervals](data/witnesses.csv) give no shortcut error. Agreement under that experimental design would be compatible with biased odds. The constants in the historical executable remain uncertain.

## The closest implementation evidence

**The choice was explicit in both directions.** The [city-library specification of 6 November 2026](https://github.com/dweigend/city-library/blob/bf186c6f85823870044642df273ad7acf878b70e/docs/development/random-exponential-poisson-contract.md#L17-L23) distinguishes PTRS from Table 1 and PTRD and chooses $0.43$ for rates from 30. [SGCL's 19 December 2026 documentation](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/docs/sgcl/math/random/next_poisson.md#L40-L44) chooses $0.445$ for PTRS. Its [test notes](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/tests/math/random.cpp#L462-L472) describe integrating the output masses and estimate the power of a chi-square test against the shift error.

| SGCL observation or claim | Comparison with the certificates |
| --- | --- |
| Height exceeds one near $14.05$ | The [loss interval for bin 21](data/witnesses.csv) contains $14.05$. The limiting height is about $1.00578$. |
| The squeeze admits too much near $28.45$ | Bin 18 gains on approximately $(28.38599324,28.44852172)$. At $28.448$ it gains while bin 38 loses. At exactly $28.45$ only bin 38 loses. The rounding matters here. |
| The envelope fails at every mean from 10 to beyond 1000 | The [union](data/components.csv) has a gap containing $10.5$. The initial component ends below $10.249$, and the next begins above $10.563$. A connected range of failures contains $[39.417,854.020]$. |
| The table shift works for all rates from 10 | SGCL's [method tests](https://github.com/pebal/sgcl/blob/760c97f5b0e91effa497c715fb4cf83eb571d60c/tests/math/random.cpp#L677-L815) use inverse bin edges, grids in the mean, and crossings of the squeeze edges. The manuscript reduces the unbounded domain analytically, encloses the remaining boxes and finds the limiting contacts in bins 33 and 327. |

The [decimal audit](../scripts/audit.py) checks these example rates against the root brackets. An excessive height is a local statement. To decide the distribution after retries, the manuscript integrates the signed errors and compares the odds of separate bins. In particular, opposite errors in bins 16 and 35 at rate 26 preclude cancellation by a common factor.

## Other sources of error

| Reference | What it tests |
| --- | --- |
| [Keeler, *Simulating Poisson random variables with large means*](https://hpaulkeeler.com/simulating-poisson-random-variables-with-large-means/) | The difference between rejecting $k<0$ and $k\le0$. Changing the fate of zero alone preserves the ratio of the probabilities of 16 and 35. |
| [NVIDIA Warp issue 2083](https://github.com/NVIDIA/warp/issues/2083) | Excess zeros on some platforms when a negative proposal is converted to an unsigned value. The witnesses here are positive before conversion. |
| [NumPy issue 31986](https://github.com/numpy/numpy/issues/31986) | Variance inflation at very large rates from floating-point evaluation. Here the rate can be 26 and the probability calculation exact. |
| [Sarkar, Chakraborty and Meel, CAV 2025](https://doi.org/10.1007/978-3-031-98679-6_11), [open paper](https://arxiv.org/abs/2506.12061) | Bounds on statistical distance for **binomial** generators, including algorithmic approximation and representation errors. The present Poisson calculation isolates the shift error before considering finite precision. |
| [Bhattacharyya et al., *Instance Dependent Testing of Samplers using Interval Conditioning*, Fig. 4 and case study](https://arxiv.org/pdf/2512.06458#page=25) | Tests perturbed Poisson routines. The [Lachesis code](https://github.com/uddaloksarkar/lachesis/blob/84eef8dfe58bd25614ac72cc346a0efb23aeb640/samplers/poisson.py#L35-L53) supplies a PTRS precedent for $0.445$. Its slow path rejects $k\le0$ and uses `lgamma(k)`. The NumPy versions below use $0.43$ and a different mass calculation. |

## Candidate formulas in source code

Each link identifies a specific implementation and revision. The column refers to the **additive shift inside the floor**. A shared shift does not establish the same output distribution across generators, precision choices, loop limits and device kernels.

| Source | Shift | Git blob |
| --- | ---: | --- |
| [NumPy 2.3.5](https://github.com/numpy/numpy/blob/v2.3.5/numpy/random/src/distributions/distributions.c#L587) | 0.43 | `157fd54d34c98be26d6584ec59910baef614cdba` |
| [NumPy 2.5.4](https://github.com/numpy/numpy/blob/v2.5.4/numpy/random/src/distributions/distributions.c#L590) | 0.43 | `39c2b1916c6cb5f5d72f93fcbda88e18dcdf26d6` |
| [NumPy 2.6.0rc1](https://github.com/numpy/numpy/blob/v2.6.0rc1/numpy/random/src/distributions/distributions.c#L647-L688) | 0.43 | `176acff9cad1c40300cc9d53bde22efcaec30daa` |
| [PyTorch 2.8.0 CPU](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/Distributions.cpp#L98) | 0.43 | `bd1d974e9bee5015f3336e6214b0bb54f0af40fe` |
| [TensorFlow 2.20.0 CPU](https://github.com/tensorflow/tensorflow/blob/v2.20.0/tensorflow/core/kernels/random_poisson_op.cc#L213-L226) | 0.43 | `3c703f5d0ca0d728f5fd6c27385bde93ab632ff5` |
| [JAX 0.4.35](https://github.com/jax-ml/jax/blob/jax-v0.4.35/jax/_src/random.py#L1401) | 0.43 | `203f72d406e517150eb462873fa0a1806760a3fe` |
| [Gonum 0.16.0](https://github.com/gonum/gonum/blob/v0.16.0/stat/distuv/poisson.go#L107-L116) | 0.43 | `fcc8968ca79cc9dd5350665b4fc5655ecba05558` |
| [Boost.Random 1.88.0, PTRD](https://github.com/boostorg/random/blob/boost-1.88.0/include/boost/random/poisson_distribution.hpp#L279-L297) | 0.445 | `1281a7d859dcbfd06c1d555b63ce5fc9f12d7625` |

Boost uses $0.43$ to place the proposal coordinate within the shortcut and $0.445$ in both candidate formulas. [Ward's discussion](https://www.orange-kiwi.com/posts/fast-integer-poisson-random-variates-for-procedural-generation/) and [companion implementation](https://github.com/royward/random-variate-poisson/blob/14a3881b4543e8f0cd45b43fd410524954790d4a/poisson_random_variate_double.c#L94-L125) illustrate this PTRD distinction.

The [executed trace](results/demo.txt) uses NumPy 2.3.5. The finite-grid analysis in §10 models the 2.5.4 expression order. Version 2.6.0rc1 computes its log mass with `random_stirlerr` and `random_bd0`. Its candidate shift is the same, but the 2.5.4 arithmetic analysis does not transfer automatically. The [negative binomial code](https://github.com/numpy/numpy/blob/v2.5.4/numpy/random/src/distributions/distributions.c#L611-L623) mixes over gamma rates. The strict mean inequality in §11 assumes exact mixing. Changing the shift can change seeded streams even at rates where both ideal laws are correct.

## Formal precedents

[Mathlib's Poisson measure](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Distributions/Poisson/Basic.html) defines the target law on the natural numbers and proves distributional properties. [SampCert](https://arxiv.org/abs/2412.01671) formalizes probabilistic programs in Lean, including retry loops and discrete Laplace and Gaussian generators. [Continuous-Eris](https://arxiv.org/abs/2605.13526) gives Rocq proofs for exact continuous samplers. These developments concern the target measure or sampler correctness. The [Challenge](../Palomar/Challenge.lean) isolates the algebraic obstruction, inequalities between Lebesgue integrals on the affected bins and the finite sweep. No earlier formalization of this PTRS obstruction surfaced in the searches.

## Search record and limits

| Search area | Terms and checks |
| --- | --- |
| WU archives, journal records, scholarly web search, arXiv full text and Zenodo-indexed pages | Title searches, Hörmann and Hoermann, transformed rejection, Poisson generator, squeeze, PTRS, PTRD, exactness, bias, correction, erratum, statistical distance and counterexample. |
| GitHub code, issue, pull request and commit searches | `"0.445" "3.6224" "PTRS"`, `"PTRS" "0.445" Poisson`, `random_poisson_ptrs`, `"0.43" "0.445" Poisson`, references to the paper, release tags, historical implementations and tests. |
| Lean and other proof libraries | Mathlib documentation, indexed Lean Zulip and Palomar pages, GitHub repositories, arXiv and verification papers using combinations of Poisson, sampler, rejection, PTRS, Lean, Rocq and formal verification. |

Searches can miss unindexed code, correspondence, inaccessible texts and results under different terminology. The distinctions above concern available evidence. They cannot settle absolute priority.
