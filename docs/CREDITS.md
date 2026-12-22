# Credits

The-Anh Vu-Le maintains the repository. The [manuscript and proof sources](https://github.com/formal-audit/lean4-numpy-poisson-rng/commit/874c8279c894cc8bf97a8024abc52c2db7b414eb) contain the PTRS analysis, rational witnesses, interval calculations and rate data. [Prior work](prior-work.md) describes Hörmann's algorithm and the implementation evidence from SGCL and other projects.

## Integration and review on 21 December 2026

The integration session began at 14:43 Pacific time. Codex CLI 0.178.0 with GPT-6 used the [formalize-math-paper workflow](https://github.com/vltanh/formalize-math-paper) version 4.8.1, Lean 4.37.1, Python 3.14 and Tectonic. The [axiom audit](../scripts/Audit.lean) adapts the workflow's Apache-2.0 audit template. The package follows the layout of [the TSP formalization](https://github.com/vltanh/lean4-tsp-parity).

Separate automated reviews examined the manuscript against the formal hypotheses and rate brackets, and checked the literature and source-code precedents. The mathematical review recomputed the bracket signs and union length. The literature review identified the SGCL notes and tests, the city-library specification and the Lachesis Poisson example. No independent human review is claimed.

Elapsed time across the original development, token use and cost were not tracked.

## Bin integrals on 22 December 2026

The proof and kernel checks ran from 08:26:44 to 08:39:28 Pacific time. Codex CLI 0.178.0 with GPT-6 used the formalize-math-paper workflow version 4.8.2, Lean 4.37.1 and Mathlib v4.37.1. A separate automated review compared the bin coordinates, integrability argument and normalization hypotheses with Sections 2 and 11. Comparator checked the statements and replayed the proofs with Lean, NanoDa and con-ron.
