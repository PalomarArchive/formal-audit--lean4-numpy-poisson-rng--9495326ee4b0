module

public import Poisson

/-! Proofs of the PTRS certificates from the library. -/

@[expose] public section

namespace PTRSCertificate
open PTRS Scalar MeasureTheory
open scoped NNReal

variable {R : Type} [Scalar R]

section
open PTRS.At26

/-- At rate 26, the shortcut exceeds the left height and the right height exceeds one. -/
theorem integer_witness :
    Q.below (lo.times lo) (q 26) ∧ Q.below (q 26) (hi.times hi) ∧
    Q.below (q 7 100) l ∧ Q.below (q 13 1000) r ∧
    Q.below (q 16) (centre26.minus (g hi l)) ∧
    Q.below (centre26.minus (g lo l)) (q 17) ∧
    Q.below (q 35) (centre26.plus (g lo r)) ∧
    Q.below (centre26.plus (g hi r)) (q 36) ∧
    Q.below ((W hi l 16).ratio ((M hi).times e0)) (q 62 100) ∧
    Q.below (q 62 100) (v lo) ∧
    Q.below (q 1003 1000) ((W lo r 35).ratio ((M lo).times e1)) ∧
    Q.below hiScale loScale :=
  PTRS.At26.integer_witness

/-- Even the relaxed restrictions at 26 exclude every nonnegative rational multiplier. -/
theorem no_rational_scale (p d : Nat) (hd : 0 < d) :
    ¬ (loScale.n*d ≤ p*loScale.d ∧ p*hiScale.d ≤ hiScale.n*d) :=
  PTRS.At26.no_rational_scale p d hd

end

/-- The square of 5.1 is 26.01. -/
theorem root_correct :
    let x := Q.times rootQ rootQ
    x.n * lambdaQ.d = lambdaQ.n * x.d :=
  PTRS.root_correct

/-- Cross multiplication at rate 26.01 gives the strict obstruction without an exponential. -/
theorem obstruction_arithmetic :
    let l := q 7002 100000
    let r := q 6845 100000
    Q.below (q 7 100) l ∧ Q.below (q 13 1000) r ∧
    Q.below (centre.minus (q 17)) (displacementQ l) ∧
    Q.below (displacementQ l) (centre.minus (q 16)) ∧
    Q.below ((q 35).minus centre) (displacementQ r) ∧
    Q.below (displacementQ r) ((q 36).minus centre) ∧
    Q.below ((weight 16).times (slopeQ l))
      (vQ.times ((weight 35).times (slopeQ r))) :=
  PTRS.obstruction_arithmetic

/-- No positive rescaling makes both heights admissible. -/
theorem no_vertical_repair (c : R) (hc : z0 < c) :
    low (rat 7002 100000 : R) ∧ high (rat 6845 100000 : R) ∧
    ¬ (v ≤ c * W 16 (rat 7002 100000) ∧ c * W 35 (rat 6845 100000) ≤ unitH) :=
  PTRS.no_vertical_repair c hc

/-- Clipping can only increase the prescribed height on bin 16. -/
theorem low_ok {E s : R} (he : ExpBox E) (hs : low s) :
    H 16 E s ≤ accept 16 E s :=
  PTRS.low_ok he hs

/-- Every s in (0.07, 0.07005) witnesses strict overacceptance. -/
theorem low_strict {E s : R} (he : ExpBox E) (l : quick < s) (r : s < rat 7005 100000) :
    low s ∧ H 16 E s < accept 16 E s :=
  PTRS.low_strict he l r

/-- Clipping can only decrease the prescribed height on bin 35. -/
theorem high_ok {E s : R} (he : ExpBox E) (hs : high s) :
    accept 35 E s ≤ H 35 E s :=
  PTRS.high_ok he hs

/-- Every s in (0.06842, 0.0685) witnesses strict underacceptance. -/
theorem high_strict {E s : R} (he : ExpBox E) (l : rat 6842 100000 < s)
    (r : s < rat 685 10000) : high s ∧ accept 35 E s < H 35 E s :=
  PTRS.high_strict he l r

/-- The prescribed and implemented heights are Lebesgue integrable in their bins. -/
theorem heights_integrable (E : ℝ≥0) :
    (IntegrableOn (height (H 16 E)) (binSet low) ∧
     IntegrableOn (height (accept 16 E)) (binSet low)) ∧
    (IntegrableOn (height (H 35 E)) (binSet high) ∧
     IntegrableOn (height (accept 35 E)) (binSet high)) :=
  PTRS.heights_integrable E

/-- The shortcut increases the area at 16 and the cap decreases it at 35. -/
theorem area_signs {E : ℝ≥0} (he : ExpBox E) :
    binArea low (H 16 E) < binArea low (accept 16 E) ∧
    binArea high (accept 35 E) < binArea high (H 35 E) :=
  PTRS.area_signs he

/-- The accepted areas cannot be proportional to the prescribed areas. -/
theorem no_common_scale {E : ℝ≥0} (he : ExpBox E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * binArea low (H 16 E) ∧
                 binArea high (accept 35 E) = c * binArea high (H 35 E) :=
  PTRS.no_common_scale he

/-- Substitution of the ideal masses rules out a common normalization to the target. -/
theorem wrong_returned_law {E : ℝ≥0} (he : ExpBox E)
    (ideal16 : binArea low (H 16 E) = emb (factor 16) / E)
    (ideal35 : binArea high (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * (emb (factor 16) / E) ∧
                 binArea high (accept 35 E) = c * (emb (factor 35) / E) :=
  PTRS.wrong_returned_law he ideal16 ideal35

/-- Every partial sum from order 64 onward lies below the upper endpoint. -/
theorem series_le_hi (n : Nat) (h : 64 ≤ n) : ¬ Q.below eHi (series n) :=
  PTRS.series_le_hi n h

/-- The least upper bound of those partial sums lies in the stated bracket. -/
theorem exp_box_of_series {E : R} (e : ExpSeries E) : ExpBox E :=
  PTRS.exp_box_of_series e

/-- The supremum specification supplies the exponential bracket. -/
theorem wrong_law_of_series {E : ℝ≥0} (e : ExpSeries E)
    (ideal16 : binArea low (H 16 E) = emb (factor 16) / E)
    (ideal35 : binArea high (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * (emb (factor 16) / E) ∧
                 binArea high (accept 35 E) = c * (emb (factor 35) / E) :=
  PTRS.wrong_law_of_series e ideal16 ideal35

/-- A larger admissible height rules out a loss. -/
theorem no_loss {l u h good : R} (a : h ≤ good) (b : good ≤ u) :
    h ≤ clip l u h :=
  PTRS.no_loss a b

/-- A smaller admissible height rules out a gain. -/
theorem no_gain {l u h good : R} (a : good ≤ h) (b : l ≤ good) :
    clip l u h ≤ h :=
  PTRS.no_gain a b

/-- Between shifts less than a unit apart, scaled integer floors take only endpoint values. -/
theorem floor_between {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d) :
    (x+b)/d = (x+a)/d ∨ (x+b)/d = (x+c)/d :=
  PTRS.floor_between hab hbc hspan

/-- Admissible endpoint heights imply admissibility for intermediate shifts on a common grid. -/
theorem interpolated_height {l u : R} {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d)
    (H' : Nat → R)
    (left : l ≤ H' ((x+a)/d) ∧ H' ((x+a)/d) ≤ u)
    (right : l ≤ H' ((x+c)/d) ∧ H' ((x+c)/d) ≤ u) :
    clip l u (H' ((x+b)/d)) = H' ((x+b)/d) :=
  PTRS.interpolated_height hab hbc hspan H' left right

end PTRSCertificate

namespace PTRSCertificate
open PTRS.Sweep

/-- Folding the encoded brackets gives the displayed final state, including the overlap and validity flags. -/
theorem atlas_sweep : run {} stream =
    ⟨1584302968048, 0, 0, 1635, 35, 783, 1337, 1554, true, true⟩ :=
  PTRS.Sweep.atlas_sweep

end PTRSCertificate
