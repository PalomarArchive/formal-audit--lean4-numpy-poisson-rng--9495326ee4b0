# Results and evidence

[Manuscript](paper/main.pdf) · [Statement of record](../Palomar/Challenge.lean) · [Proofs](../Palomar/Solution.lean) · [Reproduction](verification.md)

## Proposal and acceptance

The exact model in Theorem 1 uses independent continuous uniform coordinates, real arithmetic, exact Poisson masses and independent retries. For $\lambda\ge10$ let

$$
\begin{aligned}
b&=0.931+2.53\sqrt{\lambda}, & a&=0.02483b-0.059,\\
M&=1.1239+\frac{1.1328}{b-3.4}, & v&=0.9277-\frac{3.6224}{b-2},\\
s&=1/2-|u|, & G_c(u)&=\lambda+c+u(2a/s+b).
\end{aligned}
$$

The bin $I_k$ consists of the proposals with $k\le G_c(u)<k+1$. For $k\ge0$ the required height is $H=p_kG_c'/M$. The actual height is

$$
T=\min(C,\max(L,H)),\quad
L=v\,\mathbf{1}_{s\ge0.07},\qquad
C=\begin{cases}s & s<0.013,\\1 & s\ge0.013.\end{cases}
$$

Write $m_k=p_k/M$, $A_k=\int_{I_k}T\,du$, $\Delta_k=A_k-m_k$ and $Z=\sum_j A_j$. Substitution gives $\int_{I_k}H\,du=m_k$. Summing over retries gives $\Pr(X_c=k)=A_k/Z$. A wrong branch decision alone need not change the odds. Opposite signs of $\Delta_i$ and $\Delta_j$ for positive target masses suffice.

## Theorem 1 at rate 26

[Sections 2 and 5](paper/main.pdf#page=2) · [Cell calculations](../scripts/cells.py) · [Output](results/cells.txt)

| Bin | $u$ | $G_{.43}(u)$ | $H$ | Effect per proposal | Change per million returned draws |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 | $-0.4299$ | $16.99511925$ | $0.61961010$ | $\Delta_{16}\approx+2.85179\cdot10^{-7}$ | $+0.35237$ |
| 35 | $+0.4317$ | $35.99671234$ | $1.00305876$ | $\Delta_{35}\approx-3.53235\cdot10^{-7}$ | $-0.43397$ |

The shortcut raises the first height to $v\approx0.62153476$. The unit cap lowers the second to one. The [plot](figures/bins.svg) shows precisely the portions of the bins in which the heights differ. The remaining bins contribute their prescribed areas. The tail argument for $k\ge100$ uses the base comparison at 100 and decreasing ratios.

| Quantity | Enclosure |
| --- | --- |
| Odds of 16 versus 35, divided by target odds | $(1.00005935172,1.00005935173)$ |
| Total variation | $(4.33973249,4.33973251)\cdot10^{-7}$ |
| Mean shortfall | $(7.43304530,7.43304532)\cdot10^{-6}$ |

The expected sum of a million independent draws falls short by about 7.43. The standard deviation of the target sum is $\sqrt{26\cdot10^6}\approx5099$.

## Theorem 1 over all rates

The [table-shift calculation](results/verify.txt) verifies the reduced inequalities for $c=0.445$. Moving from $0.43$ to $0.445$ changes a floor by at most one. The ratio $p_{k+1}/p_k=\lambda/(k+1)$ puts gains below the mode and losses above it, with a separate check for the mode. Thus $Z(\mathbb E X_{.43}-\lambda)=\sum_k(k-\lambda)\Delta_k$ is negative exactly when any bin changes area.

| Claim | Result for $c=0.43$ | Evidence |
| --- | --- | --- |
| Explicit witness | For $41\le\lambda\le853$, the nearest integer to $\lambda+1.629636\sqrt{\lambda}+0.85578$ gives a loss. | [§3](paper/main.pdf#page=3), [margin check](../scripts/verify.py) |
| Bins | Each $16\le k\le1650$ has a loss interval. Each $9\le k\le43$ has a gain interval. | [§7](paper/main.pdf#page=7), [individual intervals](data/witnesses.csv) |
| Union | 783 components of total length in $(1338.97448536,1338.97448538)$. The rate 10 is included. Other endpoints are excluded. | [§8](paper/main.pdf#page=8), [components](data/components.csv), [root isolation](results/atlas.txt) |
| Longest and last components | Approximately $(39.4166669161,854.0202668000)$ and $(1584.2776214731,1584.3029680483)$. All rates at least $1584.303$ are exact. | [Decimal audit](../scripts/audit.py), [output](results/audit.txt) |
| Integers | 1,337 rates, ending at 1554. The shortcut gains at integer rates 26, 32 and 45. Every affected integer has an envelope loss. | [Integer list](data/integer_means.txt), [sweep](results/events.txt) |
| Overlap | At most two losses and one gain. At $51.915$, bin 38 gains while 64 and 65 lose. | [State transitions](../Poisson/Sweep.lean), [bracket checks](../scripts/audit.py) |
| Maximum total variation | $(7.48189,7.48190)\cdot10^{-7}$. Rate $14.879749$ supplies the lower bound in bin 22. | [§9](paper/main.pdf#page=9), [extrema](results/extremes.txt) |
| Maximum mean shortfall | $(8.73673,8.73675)\cdot10^{-6}$. Rate $28.434728$ supplies the lower bound using bins 18 and 38. | [Uniform upper bounds and point checks](../scripts/extremes.py) |

The example rates in the last rows certify lower bounds on the maxima. The exact locations of the maxima remain open.

### Reading the atlas

In each CSV row, `lower_lo` and `lower_hi` enclose the left endpoint. The `upper_` columns enclose the right endpoint. A rate strictly between `lower_hi` and `upper_lo` belongs to the interval. Inside an endpoint bracket, use the strict tests in §7. Equality at an isolated contact changes no area. In the witness file, `k` is the output bin and `cause` specifies `loss` or `gain`. In the union file, overlaps have been merged.

The primary search uses integer endpoints on a $10^{-24}$ grid with outward rounding and derivatives in $\lambda$. The decimal audit uses $x=\sqrt{\lambda}$, implicit differentiation, curvature on the right and monotonicity on the left. It checks the proposed brackets and excludes additional roots on the reduced domains. Both calculations use the analytic localization in §7.

## Theorems 2 and 3 on the center shift

[§6](paper/main.pdf#page=6) · [§13](paper/main.pdf#page=13) · [Grid certificate](results/shifts.txt) · [Real threshold certificate](results/thresholds.txt)

For $c\in[0,1]$, exactness for every $\lambda\ge10$ holds precisely on $[c_-,c_+]$. The contact on the right uses the upper edge of bin 33. The contact on the left uses the lower edge of bin 327.

| Endpoint | Strict lower bound | Strict upper bound | Contact rate, approximate |
| --- | --- | --- | ---: |
| $c_-$ | `0.4449885496229810250270783` | `0.4449885496229810250270785` | 24.13284619 |
| $c_+$ | `0.4553434417197787394310636` | `0.4553434417197787394310638` | 357.16141649 |

For $c=j/10^6$, the condition is $444989\le j\le455343$. The [grid proof](../scripts/shifts.py) uses violations at rates 24.132846 and 357.1614 for the adjacent excluded shifts. The [real proof](../scripts/thresholds.py) uses curvature and strict monotonicity of the maximum log-height to isolate each contact. The [numerical solution](results/contacts.txt) checks the contact coordinates separately. The acceptance probability on the admissible interval is $1/M$.

## Mixtures and finite precision

| Setting | Consequence and assumptions |
| --- | --- |
| [Mixtures, §11](paper/main.pdf#page=11) | For any nonnegative random rate with finite mean and exact sampling below 10, the mean shortfall is strict exactly when the rate has positive probability in the union. A gamma draw of shape $n>0$ and scale $(1-p)/p$ for $0<p<1$ therefore yields $\mathbb E X<n(1-p)/p$ under exact mixing. |
| [Printed Stirling test, §§3 and 12](paper/main.pdf#page=12) | The central loss on $[41,853]$ survives the approximation. Even with the table shift, the printed truncation at $k\ge10$ multiplies sufficiently remote bin masses by nonconstant factors greater than one and approaching one. |
| [Independent 53-bit uniforms, §10](paper/main.pdf#page=10) | At 26, use the 2.5.4 expression order, binary64 arithmetic, exact floor and half shifts, relative errors at most $10^{-15}$ for constants, arithmetic and square root, and absolute log errors at most $10^{-14}$. The [rounding budget](results/numerics.txt) and [area perturbation](results/cells.txt) give odds inflation in $[59.16,59.55]$ parts per million. |
| [PCG64 trace](results/demo.txt) | With NumPy 2.3.5, `np.random.default_rng(3592692).poisson(26)` returns 16 on the first pair, with $H<V<v$. The [state comparison](../scripts/demo.py) checks pair consumption. A seed illustrates one decision. |

## Lean statements

The [Solution](../Palomar/Solution.lean) uses the namespace `PTRSCertificate`. The [metadata](../Palomar/formalization.yaml) maps each declaration to its manuscript section. The [audit](results/lean.txt) reports the axioms used by its proof.

| Declarations | Library and mathematical scope |
| --- | --- |
| `integer_witness`, `no_rational_scale` | [Integer](../Poisson/Integer.lean) checks closed rational bounds at 26 using $5.09901$ and $5.09902$ and finite Taylor sums. It excludes every $p/d$ with natural $p$ and positive $d$ from the relaxed scale constraints. The real exponential estimate at 26 is in the manuscript. |
| `root_correct`, `obstruction_arithmetic` | [Constants](../Poisson/Constants.lean) and [Geometry](../Poisson/Geometry.lean) check $5.1^2=26.01$, bin membership and $W_{16}(0.07002)<v W_{35}(0.06845)$ by cross multiplication. Here $W_k=(\lambda^k/k!)(b+a/s^2)$. |
| `no_vertical_repair` | [Law](../Poisson/Law.lean) rules out any positive scalar satisfying both height constraints at those coordinates. |
| `low_ok`, `low_strict`, `high_ok`, `high_strict` | [Bins](../Poisson/Bins.lean) proves the signs on whole bins at 26.01 and strict inequalities on $(0.07,0.07005)$ and $(0.06842,0.0685)$ given `ExpBox`. |
| `heights_integrable` | [Area](../Poisson/Area.lean) proves Lebesgue integrability of the prescribed and accepted heights in bins 16 and 35 for every nonnegative $E$. |
| `area_signs`, `no_common_scale`, `wrong_returned_law` | [Law](../Poisson/Law.lean) and [Order](../Poisson/Order.lean) use strict inequalities between the integrals to exclude a common multiplier. The target-mass conclusion assumes the ideal integral identities. |
| `series_le_hi`, `exp_box_of_series`, `wrong_law_of_series` | [Series](../Poisson/Series.lean) bounds the rational partial sums for $n\ge64$ at 26.01. If $E$ is their supremum, it satisfies `ExpBox`. The ideal integral identities then give the target-mass obstruction. |
| `no_loss`, `no_gain`, `floor_between`, `interpolated_height` | [Geometry](../Poisson/Geometry.lean) gives one-sided clipping comparisons and floor interpolation for natural numerators on a common grid with span less than one unit. |
| `atlas_sweep` | [Sweep](../Poisson/Sweep.lean) and [Events](../Poisson/Events.lean) evaluate a fold over the literal list. The final state records active bins, starts, components, integer total, last integer, simultaneous overlap and validity. |

### Bin integrals at rate 26.01

[Real](../Poisson/Real.lean) instantiates the [scalar laws](../Poisson/Defs.lean) on the nonnegative reals with truncated subtraction. For a bin predicate $B$, `binArea B f` integrates the real value of $f$ over the nonnegative real coordinates $s$ satisfying $B$. On bin 16 the inverse coordinate map is $u=s-1/2$, and on bin 35 it is $u=1/2-s$. Both preserve length, so these integrals give the areas in the proposal coordinate.

The bins are measurable subsets of $(0,1/2]$. Arithmetic and measurable branch tests give measurable heights. Since $s>0.055$ at 16 and $s>0.067$ at 35, monotonicity bounds the prescribed heights by their values at those lower endpoints. The accepted heights are at most one. These bounds on sets of finite measure give integrability.

The [strict comparison proof](../Poisson/Area.lean) applies only to integrable heights. For $E$ in the bracket, $T-H$ at 16 and $H-T$ at 35 are nonnegative on their bins and positive throughout the respective witness intervals. Each difference has support of positive measure in its bin, so its integral is positive. Linearity gives the strict inequalities between the bin integrals.

The [manuscript](paper/main.pdf#page=11) identifies $E$ with $e^{26.01}$. [Section 2](paper/main.pdf#page=2) derives the ideal integral identities by substitution on a unit bin and sums over retries. These steps are outside Lean.

### Boundary data

The [event encoder](../scripts/events.py) connects CSV brackets to ticks outside Lean. The formal sweep does not prove the analytic localization or the correctness of the root enclosures.
