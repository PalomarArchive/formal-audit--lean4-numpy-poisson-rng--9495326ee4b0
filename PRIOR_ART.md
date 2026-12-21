# Literature and implementation review

Review date 21 December 2026. This is a targeted search for prior counterexamples, corrections and proofs. The priority assessment is provisional.

## What would count as a precedent?

1. An explicit observation that the displayed PTRS center differs from the table would predate an observation of that discrepancy.
2. An example violating a required inequality with shift 0.43 would predate the geometric counterexample.
3. An argument showing that rejection and retry return the wrong law would predate the distributional disproof. A single differing draw alone does not prove it.
4. A validated description of the full failure set, or a universal proof for the corrected shifts, would predate the corresponding stronger result.

**Already known.** The table shift, the use of that shift to generate Poisson counts and the change-of-variables argument all date to the original research. There is no priority claim for 0.445. The more defensible contribution is a proof that 0.43 changes the returned law, with a classification of rates, error bounds and a proof of the exact interval of admissible center shifts.

## Original sources

| Source | Evidence and relevance |
| --- | --- |
| W. Hörmann, [WU Preprint 2, 1992](https://research.wu.ac.at/ws/portalfiles/portal/18953249/document.pdf) | Section 3, Table 1 gives center μ + 0.445 and half-width 0.43. Both PTRD branches use 0.445. PTRS Step 1 adds 0.43. Step 2 permits zero. The author describes numerical checks of the table parameters and an empirical comparison in Table 2. |
| W. Hörmann, [WU Preprint 4, December 1992](https://doi.org/10.57938/521e116d-f596-401d-91ae-6c3cdd62902b), [full text](https://research.wu.ac.at/ws/portalfiles/portal/18961672/document.pdf) | Visual inspection of the PDF, pages 4–6 and 8–9. Section 2 specifies the squeeze rectangle. Section 3, Table 2 again separates the center 0.445 from the half-width 0.43 and reports numerical verification for finite rates. Section 4.2 discusses ideal-input exactness of the general method. No disproof of the 0.43 recipe appears there. |
| W. Hörmann, [Insurance: Mathematics and Economics 12 (1993), 39–45](https://doi.org/10.1016/0167-6687(93)90997-4) | Published PTRS Step 1 on p. 43 has 0.43. The scan is less clear on the zero convention. We follow the preprint and NumPy and use positive bin odds for the counterexample. The text recognizes factorial approximation and evaluates practical accuracy empirically. It gives no formal assertion of zero machine error. |
| W. Hörmann and G. Derflinger, [WU Preprint 10, 1994](https://doi.org/10.57938/e2c380bf-8834-4fa8-b224-13b0bf8796ca) | General transformed rejection and its relation to the ratio of uniforms. The change of variables requires a valid dominating envelope. The counterexample concerns that hypothesis for a particular formula. |
| [NIST DLMF, Section 5.11](https://dlmf.nist.gov/5.11) | Stirling expansion and signed remainder. These facts bound the approximation separately from errors introduced by the transform. |

The original recursive-probability comparison could share the same transform. Both tests would automatically clip heights above one, even after removing the shortcut from the reference implementation. None of the positive powers of ten tested has a shortcut gain. The original executable and its precise constants have not been established.

## Closely related reports

- [H. P. Keeler on Poisson simulation](https://hpaulkeeler.com/simulating-poisson-random-variables-with-large-means/) discusses treatment of zero in PTRS. The odds of 16 against 35 are insensitive to the zero convention.
- [NumPy issue 31986](https://github.com/numpy/numpy/issues/31986) reports very-large-rate variance inflation from floating-point cancellation. The moderate-rate example survives exact arithmetic.
- [NVIDIA Warp issue 2083](https://github.com/NVIDIA/warp/issues/2083) concerns conversion of a negative proposal to an unsigned quantity. Here both witnesses are strictly positive.
- [Sarkar, Chakraborty and Meel (2025)](https://arxiv.org/abs/2506.12061) analyze binomial samplers using statistical distance. Related evaluation method, different sampler.
- [Boost.Random](https://github.com/boostorg/random/blob/develop/include/boost/random/poisson_distribution.hpp) and an [integer implementation discussion](https://www.orange-kiwi.com/posts/fast-integer-poisson-random-variates-for-procedural-generation/) show the existing PTRD choice of 0.445. An implementation with this constant supplies prior art for its use.

## Source inspection

The following entries compare candidate formulas. Only the NumPy 2.3.5 trace was executed here. The other rows are source observations. A common proposal formula alone says nothing conclusive about precision, iteration limits, device kernels or bitstream behavior.

| File and version | Candidate shift | Inspected Git blob |
| --- | --- | --- |
| [NumPy 2.3.5](https://github.com/numpy/numpy/blob/v2.3.5/numpy/random/src/distributions/distributions.c#L587) | 0.43 | 157fd54d34c98be26d6584ec59910baef614cdba |
| [NumPy 2.5.4](https://github.com/numpy/numpy/blob/v2.5.4/numpy/random/src/distributions/distributions.c#L590) | 0.43 | 39c2b1916c6cb5f5d72f93fcbda88e18dcdf26d6 |
| [NumPy 2.6.0rc1](https://github.com/numpy/numpy/blob/v2.6.0rc1/numpy/random/src/distributions/distributions.c#L667) | 0.43, changed log mass computation | 176acff9cad1c40300cc9d53bde22efcaec30daa |
| [PyTorch 2.8.0 CPU](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/Distributions.cpp#L98) | 0.43 | bd1d974e9bee5015f3336e6214b0bb54f0af40fe |
| [TensorFlow 2.20.0 CPU](https://github.com/tensorflow/tensorflow/blob/v2.20.0/tensorflow/core/kernels/random_poisson_op.cc#L214) | 0.43 | 3c703f5d0ca0d728f5fd6c27385bde93ab632ff5 |
| [JAX 0.4.35](https://github.com/jax-ml/jax/blob/jax-v0.4.35/jax/_src/random.py#L1401) | 0.43, bounded loop | 203f72d406e517150eb462873fa0a1806760a3fe |

NumPy's distribution source also implements the gamma–Poisson mixture in random_negative_binomial. The strict downward sign in the paper assumes exact gamma mixing and unbounded arithmetic. A shift change alters seeded sequences and requires a separate compatibility decision.

## Search record and assessment

The review used indexed scholarly and general web results, arXiv, WU records and full texts, and GitHub issue, pull request, commit and source searches. Search families included the paper's title, Hörmann and Hoermann, and the following terms in combinations.

- `"PTRS" "Poisson" ("0.43" OR "0.445") (wrong OR typo OR bias OR errata OR corrigendum)`
- `"0.445" "0.43" "PTRS" Poisson numpy exact bias random variate`
- `"Poisson" "transformed rejection" ("counterexample" OR "squeeze condition" OR "incorrect" OR "bug") Hörmann`
- `"Poisson" "PTRS" Hörmann bias` with arXiv, Zenodo and GitHub filters
- `"New generators of normal and Poisson deviates" filetype:pdf Hoermann`
- GitHub searches involving `random_poisson_ptrs`, `PTRS 0.445 Poisson`, `0.43 0.445 Poisson`, and the author's name with Poisson and bias

No located source established a failure of positive-bin odds from the 0.43 shift or a classification of its affected rates. The search cannot exclude unindexed correspondence, private reports, unpublished work, old implementation notes, inaccessible works or missed terminology. A claim of definitive first discovery would go beyond this evidence.
