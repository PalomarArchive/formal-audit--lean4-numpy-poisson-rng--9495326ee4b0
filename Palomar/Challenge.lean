module

public import Std
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bias in the PTRS Poisson sampler

The proposal adds 0.43 to the rate. Its displacement from the center is
±g(s), where s = 1/2 − |u|. The shortcut raises heights to v for s ≥ 0.07.
The cap lowers them to 1, or to s when s < 0.013.

At 26 the square root and Taylor bounds give incompatible scale constraints.
At 26.01 the square root is rational. The area statements use Lebesgue
integrals in s on the bins for 16 and 35. The prescribed and accepted heights
are integrable. Their strict inequalities on open subintervals give opposite
area errors, which exclude a common retry normalization. The target-mass
conclusions assume the ideal integral identities from Section 2 and either
the exponential bracket or its supremum specification from Section 11.
The final calculation takes the listed event codes as input.
It does not derive the underlying roots or the universal bounds on shifts.
-/

@[expose] public section

/- The rational certificates use Lean's natural number power operation. -/
attribute [local instance high] instPowNat

/-! ## Nonnegative fractions and scalar laws
The denominator of a fraction is its stored predecessor plus one. Subtraction
truncates at zero and division by zero gives zero. -/
namespace PTRS

/-- A nonnegative fraction with denominator stored as its predecessor. -/
structure Q where
  n : Nat
  predDen : Nat

/-- Positive denominator. -/
def Q.d (a : Q) := a.predDen + 1
/-- The fraction n/d for positive d, with zero denominator interpreted as one. -/
def q (n : Nat) (d : Nat := 1) : Q := ⟨n, d - 1⟩
/-- Sum by cross multiplication. -/
def Q.plus (x y : Q) := q (x.n*y.d + y.n*x.d) (x.d*y.d)
/-- Difference truncated at zero. -/
def Q.minus (x y : Q) := q (x.n*y.d - y.n*x.d) (x.d*y.d)
/-- Product of fractions. -/
def Q.times (x y : Q) := q (x.n*y.n) (x.d*y.d)
/-- Quotient, with zero divisor mapped to zero. -/
def Q.ratio (x y : Q) := if y.n = 0 then q 0 else q (x.n*y.d) (x.d*y.n)
/-- Strict comparison by cross multiplication. -/
def Q.below (x y : Q) := x.n*y.d < y.n*x.d

/-- The order and arithmetic laws used in the proofs. Intended instance:
nonnegative reals with division by zero set to zero. -/
class Scalar (R : Type) extends LE R, LT R, Add R, Sub R, Mul R, Div R where
  emb : Q → R
  ltQ : ∀ x y, emb x < emb y ↔ Q.below x y
  plusQ : ∀ x y, emb x + emb y = emb (x.plus y)
  minusQ : ∀ x y, emb x - emb y = emb (x.minus y)
  timesQ : ∀ x y, emb x * emb y = emb (x.times y)
  ratioQ : ∀ x y, emb x / emb y = emb (x.ratio y)
  leRefl : ∀ x : R, x ≤ x
  leTrans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  ltLe : ∀ {x y z : R}, x < y → y ≤ z → x < z
  leLt : ∀ {x y z : R}, x ≤ y → y < z → x < z
  weaken : ∀ {x y : R}, x < y → x ≤ y
  notLe : ∀ {x y : R}, x < y → y ≤ x → False
  compare : ∀ x y : R, x ≤ y ∨ y < x
  addMono : ∀ {u v : R}, ∀ a : R, u ≤ v → a + u ≤ a + v
  subAnti : ∀ {u v : R}, ∀ a : R, u ≤ v → a - v ≤ a - u
  prodMono : ∀ {a b x y : R}, a ≤ b → x ≤ y → a * x ≤ b * y
  divAnti : ∀ {u v : R}, ∀ a : R, emb (q 0) < u → u ≤ v → a/v ≤ a/u
  zeroLe : ∀ x : R, emb (q 0) ≤ x
  oneMul : ∀ a : R, emb (q 1) * a = a
  zeroMul : ∀ a : R, emb (q 0) * a = emb (q 0)
  comm : ∀ a b : R, a*b = b*a
  assoc : ∀ a b c : R, (a*b)*c = a*(b*c)
  posMul : ∀ {a b c : R}, a < b → emb (q 0) < c → a*c < b*c

attribute [instance low] Scalar.toLE Scalar.toLT Scalar.toAdd Scalar.toSub Scalar.toMul Scalar.toDiv

open Scalar
variable {R : Type} [Scalar R]

/-- Embed a nonnegative fraction in the scalar type. -/
def rat (n : Nat) (d : Nat := 1) : R := emb (q n d)

/-! ## Parameters at rate 26.01 -/

/-- Rate 26.01. -/
def lambdaQ := q 2601 100
/-- Candidate square root 5.1. -/
def rootQ := q 51 10

/-- Linear coefficient 0.931 + 2.53√λ. -/
def bQ := (q 931 1000).plus ((q 253 100).times rootQ)
/-- Tail coefficient 0.02483b − 0.059. -/
def aQ := ((q 2483 100000).times bQ).minus (q 59 1000)
/-- Envelope multiplier M = 1.1239 + 1.1328/(b − 3.4). -/
def invAlpha := (q 11239 10000).plus
    ((q 11328 10000).ratio (bQ.minus (q 34 10)))
/-- Shortcut height 0.9277 − 3.6224/(b − 2). -/
def vQ := (q 9277 10000).minus ((q 36224 10000).ratio (bQ.minus (q 2)))
/-- Rate plus the PTRS shift 0.43. -/
def centre := lambdaQ.plus (q 43 100)
/-- Factorial on the natural numbers. -/
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

/-- lambda^k / k! -/
def weight (k : Nat) := q (2601^k) (100^k * fac k)

/-- Numerator of the sum through term n over denominator 100^n * n!. -/
def seriesNum : Nat → Nat
  | 0 => 1
  | n+1 => 100*(n+1)*seriesNum n + 2601^(n+1)

/-- Exponential series through term n at rate 26.01. -/
def series (n : Nat) := q (seriesNum n) (100^n * fac n)
/-- Partial sum through term 64. -/
def eLo := series 64
/-- Upper endpoint obtained by adding another copy of term 64. -/
def eHi := eLo.plus (weight 64)

/-- Closed bracket for a possible exponential value. -/
def ExpBox (E : R) := emb eLo ≤ E ∧ E ≤ emb eHi

/-- Tail coefficient in the scalar model. -/
def a : R := emb aQ
/-- Linear coefficient in the scalar model. -/
def b : R := emb bQ
/-- Shortcut height in the scalar model. -/
def v : R := emb vQ
/-- Half the width of the horizontal proposal domain. -/
def half : R := rat 1 2
/-- The shortcut applies for s ≥ 0.07. -/
def quick : R := rat 7 100
/-- The outer cap applies for s < 0.013. -/
def tail : R := rat 13 1000
/-- Scalar zero. -/
def z0 : R := rat 0
/-- Height of the unit square. -/
def unitH : R := rat 1
/-- Absolute displacement from the center, with s = 1/2 − |u|. -/
def g (s : R) := (half - s) * (b + (rat 2 * a) / s)
/-- Derivative of the proposal with respect to u. -/
def jac (s : R) := b + a / (s*s)
/-- Poisson weight λ^k/k! divided by the envelope multiplier. -/
def factor (k : Nat) := (weight k).ratio invAlpha
/-- Prescribed height for bin k, exponential E and coordinate s. -/
def H (k : Nat) (E s : R) := (emb (factor k) / E) * jac s

noncomputable section
open Classical

/-- Left bin 16, with candidate in [16, 17). -/
def low (s : R) : Prop :=
  z0 < s ∧ s ≤ half ∧ emb (centre.minus (q 17)) < g s ∧ g s ≤ emb (centre.minus (q 16))

/-- Right bin 35, with candidate in [35, 36). -/
def high (s : R) : Prop :=
  z0 < s ∧ s ≤ half ∧ emb ((q 35).minus centre) ≤ g s ∧ g s < emb ((q 36).minus centre)

/-- Lower acceptance bound from the squeeze. -/
def shortcut (s : R) := if quick ≤ s then (v : R) else z0
/-- Upper acceptance bound from the outer test and the unit square. -/
def cap (s : R) := if s < tail then s else unitH
/-- Maximum of the lower bound and the height. -/
def raiseTo (l h : R) := if h < l then l else h
/-- Minimum of the cap and the height. -/
def cut (c h : R) := if c < h then c else h
/-- Height after applying the squeeze and the cap. -/
def accept (k : Nat) (E s : R) := cut (cap s) (raiseTo (shortcut s) (H k E s))

/-- Clipping with lower bound l and upper bound u. -/
def clip (l u h : R) := cut u (raiseTo l h)

end

/-- Fractional displacement at a rational s. -/
def displacementQ (s : Q) : Q :=
  ((q 1 2).minus s).times (bQ.plus (((q 2).times aQ).ratio s))

/-- Derivative at a rational s. -/
def slopeQ (s : Q) : Q := bQ.plus (aQ.ratio (s.times s))

/-- Unscaled Poisson weight times the proposal derivative. -/
def W (k : Nat) (s : R) := emb (weight k) * jac s

/-- E is the least upper bound of partial sums of order at least 64. -/
def ExpSeries (E : R) : Prop :=
  (∀ n, 64 ≤ n → emb (series n) ≤ E) ∧
  (∀ u : R, (∀ n, 64 ≤ n → emb (series n) ≤ u) → E ≤ u)

/-! ## Bounds at rate 26 -/
namespace At26

/-- Lower square root bound at rate 26. -/
def lo := q 509901 100000
/-- Upper square root bound at rate 26. -/
def hi := q 509902 100000
/-- Left test coordinate s = 0.0701. -/
def l := q 701 10000
/-- Right test coordinate s = 0.0683. -/
def r := q 683 10000
/-- Center 26.43. -/
def centre26 := q 2643 100
/-- Linear coefficient evaluated at a square root bound x. -/
def b (x : Q) := (q 931 1000).plus ((q 253 100).times x)
/-- Tail coefficient evaluated at x. -/
def a (x : Q) := ((q 2483 100000).times (b x)).minus (q 59 1000)
/-- Shortcut height evaluated at x. -/
def v (x : Q) := (q 9277 10000).minus ((q 36224 10000).ratio ((b x).minus (q 2)))
/-- Envelope multiplier evaluated at x. -/
def M (x : Q) := (q 11239 10000).plus ((q 11328 10000).ratio ((b x).minus (q 34 10)))
/-- Absolute proposal displacement evaluated at x and s. -/
def g (x s : Q) :=
  ((q 1 2).minus s).times ((b x).plus (((q 2).times (a x)).ratio s))
/-- Poisson weight 26^k/k!. -/
def weight (k : Nat) := q (26^k) (fac k)
/-- Poisson weight times the derivative evaluated at x and s. -/
def W (x s : Q) (k : Nat) :=
  (weight k).times ((b x).plus ((a x).ratio (s.times s)))
/-- Numerator of the exponential series at 26 over denominator n!. -/
def num : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*num n + 26^(n+1)
/-- Partial sum through term 64 at rate 26. -/
def e0 := q (num 64) (fac 64)
/-- Sum e0 plus term 64 at rate 26. -/
def e1 := e0.plus (weight 64)
/-- Relaxed lower bound on the multiplier from bin 16. -/
def loScale := (v lo).ratio (W hi l 16)
/-- Relaxed upper bound on the multiplier from bin 35. -/
def hiScale := (q 1).ratio (W lo r 35)

end At26
end PTRS

noncomputable section
namespace PTRS
open scoped NNReal
open MeasureTheory

/-- Evaluate a fraction in the nonnegative reals. -/
def Q.value (x : Q) : ℝ≥0 := x.n / (x.d : ℝ≥0)

/-- The scalar arithmetic of the sampler, with truncated subtraction. -/
instance realScalar : Scalar ℝ≥0 :=
  have pos : ∀ x : Q, 0 < x.d := fun x => Nat.succ_pos _
  have den : ∀ x : Q, 0 < (x.d : ℝ≥0) := fun x => Nat.cast_pos.mpr (pos x)
  have frac : ∀ (n d : Nat), 0 < d → (q n d).value = n / (d : ℝ≥0) := by
    intro n d hd
    simp [Q.value, Q.d, q, Nat.sub_add_cancel hd]
  have zero : (q 0).value = 0 := by simp [Q.value, q]
  have one : (q 1).value = 1 := by simp [Q.value, Q.d, q]
  { emb := Q.value
    ltQ := by
      intro x y
      rw [Q.value, Q.value, div_lt_div_iff₀ (den x) (den y), Q.below]
      exact_mod_cast Iff.rfl
    plusQ := by
      intro x y
      rw [Q.plus, frac _ _ (Nat.mul_pos (pos x) (pos y)),
        Q.value, Q.value, div_add_div _ _ (den x).ne' (den y).ne', mul_comm (x.d : ℝ≥0) y.n]
      simp only [Nat.cast_add, Nat.cast_mul]
    minusQ := by
      intro x y
      rw [Q.minus, frac _ _ (Nat.mul_pos (pos x) (pos y)),
        Nat.cast_tsub, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, tsub_div,
        mul_div_mul_right _ _ (den y).ne', mul_comm (x.d : ℝ≥0) y.d,
        mul_div_mul_right _ _ (den x).ne']
      rfl
    timesQ := by
      intro x y
      rw [Q.times, frac _ _ (Nat.mul_pos (pos x) (pos y)),
        Q.value, Q.value, div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]
    ratioQ := by
      intro x y
      unfold Q.ratio
      split
      · simp [Q.value, q, *]
      · rw [frac _ _ (Nat.mul_pos (pos x) (Nat.pos_of_ne_zero (n := y.n) (by assumption))),
          Q.value, Q.value, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
          Nat.cast_mul, Nat.cast_mul]
    leRefl := le_refl
    leTrans := le_trans
    ltLe := lt_of_lt_of_le
    leLt := lt_of_le_of_lt
    weaken := le_of_lt
    notLe := not_le_of_gt
    compare := le_or_gt
    addMono := fun a h => add_le_add_right h a
    subAnti := fun a h => tsub_le_tsub_left h a
    prodMono := mul_le_mul'
    divAnti := fun _ h => div_le_div_of_nonneg_left zero_le (zero ▸ h)
    zeroLe := fun _ => zero ▸ zero_le
    oneMul := by simp [one]
    zeroMul := by simp [zero]
    comm := mul_comm
    assoc := mul_assoc
    posMul := fun h hc => mul_lt_mul_of_pos_right h (zero ▸ hc) }

/-- A bin of nonnegative coordinates as a subset of the real line. -/
def binSet (B : ℝ≥0 → Prop) : Set ℝ := {s | 0 ≤ s ∧ B s.toNNReal}

/-- Real-valued height in the coordinate s = 1/2 − |u|. -/
def height (f : ℝ≥0 → ℝ≥0) (s : ℝ) : ℝ := f s.toNNReal

/-- Lebesgue area under a height on the given bin. -/
def binArea (B : ℝ≥0 → Prop) (f : ℝ≥0 → ℝ≥0) : ℝ≥0 :=
  ⟨∫ s in binSet B, height f s, integral_nonneg fun _ => NNReal.coe_nonneg _⟩

end PTRS
end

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
    Q.below hiScale loScale := by sorry

/-- Even the relaxed restrictions at 26 exclude every nonnegative rational multiplier. -/
theorem no_rational_scale (p d : Nat) (hd : 0 < d) :
    ¬ (loScale.n*d ≤ p*loScale.d ∧ p*hiScale.d ≤ hiScale.n*d) := by sorry

end

/-- The square of 5.1 is 26.01. -/
theorem root_correct :
    let x := Q.times rootQ rootQ
    x.n * lambdaQ.d = lambdaQ.n * x.d := by sorry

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
      (vQ.times ((weight 35).times (slopeQ r))) := by sorry

/-- No positive rescaling makes both heights admissible. -/
theorem no_vertical_repair (c : R) (hc : z0 < c) :
    low (rat 7002 100000 : R) ∧ high (rat 6845 100000 : R) ∧
    ¬ (v ≤ c * W 16 (rat 7002 100000) ∧ c * W 35 (rat 6845 100000) ≤ unitH) := by sorry

/-- Clipping can only increase the prescribed height on bin 16. -/
theorem low_ok {E s : R} (he : ExpBox E) (hs : low s) :
    H 16 E s ≤ accept 16 E s := by sorry

/-- Every s in (0.07, 0.07005) witnesses strict overacceptance. -/
theorem low_strict {E s : R} (he : ExpBox E) (l : quick < s) (r : s < rat 7005 100000) :
    low s ∧ H 16 E s < accept 16 E s := by sorry

/-- Clipping can only decrease the prescribed height on bin 35. -/
theorem high_ok {E s : R} (he : ExpBox E) (hs : high s) :
    accept 35 E s ≤ H 35 E s := by sorry

/-- Every s in (0.06842, 0.0685) witnesses strict underacceptance. -/
theorem high_strict {E s : R} (he : ExpBox E) (l : rat 6842 100000 < s)
    (r : s < rat 685 10000) : high s ∧ accept 35 E s < H 35 E s := by sorry

/-- The prescribed and implemented heights are Lebesgue integrable in their bins. -/
theorem heights_integrable (E : ℝ≥0) :
    (IntegrableOn (height (H 16 E)) (binSet low) ∧
     IntegrableOn (height (accept 16 E)) (binSet low)) ∧
    (IntegrableOn (height (H 35 E)) (binSet high) ∧
     IntegrableOn (height (accept 35 E)) (binSet high)) := by sorry

/-- The shortcut increases the area at 16 and the cap decreases it at 35. -/
theorem area_signs {E : ℝ≥0} (he : ExpBox E) :
    binArea low (H 16 E) < binArea low (accept 16 E) ∧
    binArea high (accept 35 E) < binArea high (H 35 E) := by sorry

/-- The accepted areas cannot be proportional to the prescribed areas. -/
theorem no_common_scale {E : ℝ≥0} (he : ExpBox E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * binArea low (H 16 E) ∧
                 binArea high (accept 35 E) = c * binArea high (H 35 E) := by sorry

/-- Substitution of the ideal masses rules out a common normalization to the target. -/
theorem wrong_returned_law {E : ℝ≥0} (he : ExpBox E)
    (ideal16 : binArea low (H 16 E) = emb (factor 16) / E)
    (ideal35 : binArea high (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * (emb (factor 16) / E) ∧
                 binArea high (accept 35 E) = c * (emb (factor 35) / E) := by sorry

/-- Every partial sum from order 64 onward lies below the upper endpoint. -/
theorem series_le_hi (n : Nat) (h : 64 ≤ n) : ¬ Q.below eHi (series n) := by sorry

/-- The least upper bound of those partial sums lies in the stated bracket. -/
theorem exp_box_of_series {E : R} (e : ExpSeries E) : ExpBox E := by sorry

/-- The supremum specification supplies the exponential bracket. -/
theorem wrong_law_of_series {E : ℝ≥0} (e : ExpSeries E)
    (ideal16 : binArea low (H 16 E) = emb (factor 16) / E)
    (ideal35 : binArea high (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * (emb (factor 16) / E) ∧
                 binArea high (accept 35 E) = c * (emb (factor 35) / E) := by sorry

/-- A larger admissible height rules out a loss. -/
theorem no_loss {l u h good : R} (a : h ≤ good) (b : good ≤ u) :
    h ≤ clip l u h := by sorry

/-- A smaller admissible height rules out a gain. -/
theorem no_gain {l u h good : R} (a : good ≤ h) (b : l ≤ good) :
    clip l u h ≤ h := by sorry

/-- Between shifts less than a unit apart, scaled integer floors take only endpoint values. -/
theorem floor_between {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d) :
    (x+b)/d = (x+a)/d ∨ (x+b)/d = (x+c)/d := by sorry

/-- Admissible endpoint heights imply admissibility for intermediate shifts on a common grid. -/
theorem interpolated_height {l u : R} {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d)
    (H' : Nat → R)
    (left : l ≤ H' ((x+a)/d) ∧ H' ((x+a)/d) ≤ u)
    (right : l ≤ H' ((x+c)/d) ∧ H' ((x+c)/d) ≤ u) :
    clip l u (H' ((x+b)/d)) = H' ((x+b)/d) := by sorry

end PTRSCertificate

/-! ## Boundary data
Each code is four times a tick in units of 10⁻⁹ plus a tag. Tags 0 and 1
open and close a loss. Tags 2 and 3 open and close a gain. The first rate,
10, is included. Subsequent brackets extend two ticks to the right.
The validity flag tests order, integer separation and allowed overlaps. -/
namespace PTRS.Sweep

/-- Ticks per unit rate. -/
def scale := 1000000000

/-- Active bins, openings, union totals and validity flags at the last tick. -/
structure State where
  last : Nat := 0
  loss : Nat := 0
  gain : Nat := 0
  lossStarts : Nat := 0
  gainStarts : Nat := 0
  components : Nat := 0
  integerCount : Nat := 0
  lastInteger : Nat := 0
  triple : Bool := false
  ok : Bool := true
  deriving DecidableEq, Repr

/-- Process a boundary and count integers in the preceding active span. -/
def step (z : State) (code : Nat) : State :=
  let n := code / 4
  let op := code % 4
  let l := z.loss + (if op = 0 then 1 else 0) - (if op = 1 then 1 else 0)
  let g := z.gain + (if op = 2 then 1 else 0) - (if op = 3 then 1 else 0)
  let first := z.last == 0
  let was := z.loss + z.gain > 0
  let seen := (if was then n / scale - z.last / scale else 0)
  let valid := if first then code == 40*scale else
    z.last + 2 < n && n % scale != 0 && (n + 2) / scale == n / scale
  { last := n
    loss := l
    gain := g
    lossStarts := z.lossStarts + (if op = 0 then 1 else 0)
    gainStarts := z.gainStarts + (if op = 2 then 1 else 0)
    components := z.components + (if was then 0 else 1)
    integerCount := z.integerCount + seen + (if first then 1 else 0)
    lastInteger := if first then 10 else if seen > 0 then n / scale else z.lastInteger
    triple := z.triple || (l + g == 3)
    ok := z.ok && valid && (op != 1 || z.loss != 0) && (op != 3 || z.gain != 0)
      && l ≤ 2 && g ≤ 1 }

/-- Fold the tagged boundaries from left to right. -/
def run (z : State) (xs : List Nat) := xs.foldl step z

/- Block i begins at offset 40i in the ordered stream. -/
def part0 : List Nat := [40000000000, 40993206597, 42255862052, 44249342881, 45405353380, 47520486285, 48584405924, 50806702613,
  51789725724, 54107667209, 55018671848, 57422872965, 58269069720, 60751734165, 61539092352, 64093640589,
  64827180404, 67447986261, 68131985968, 69014522326, 69017213663, 70814184565, 71452331608, 74084732122,
  74144382423, 74191675873, 74787179716, 77579930857, 78135608952, 79117218550, 79223081635, 80978451429,
  81496795856, 84115753826, 84259073387, 84386770293, 84870000188, 87804449741, 88254553140, 89083521926]
def part1 : List Nat := [89257061231, 91231080053, 91649847652, 94023237586, 94220943927, 94666277761, 95055330452, 98109683829,
  98470495396, 98937236802, 99153995979, 101560961913, 101894877884, 103827546462, 104058999203, 105019796653,
  105328050092, 108485892113, 108695938582, 108769616944, 108938340659, 111958970293, 112219212628, 113543972978,
  113794086891, 115438769769, 115676497568, 118373031266, 118628041123, 118925044429, 119141155840, 122417562345,
  122612892864, 123184344170, 123441787971, 125916104689, 126091433424, 127979013714, 128236728835, 129420464781]
def part2 : List Nat := [129576519900, 132758031382, 132930447209, 133014110259, 133067910700, 136445867009, 136565378904, 137522293114,
  137775046871, 139966548937, 140068710996, 142272611786, 142520540139, 143492326777, 143577705808, 147009727666,
  147023042737, 147092173500, 147251493839, 150558546861, 150611934692, 151734317230, 151968726883, 154098696529,
  154136819672, 156447000642, 156672984079, 157643355953, 157666667664, 161148348162, 161192395745, 161201326180,
  161364945207, 164740650440, 164745692517, 165838885602, 166045232667, 168284502820, 168303128501, 170519099082]
def part3 : List Nat := [170714418079, 171832752364, 171864591189, 175189439110, 175373027871, 175385274352, 175429973045, 178941949868,
  178999171173, 179850324162, 180021548135, 182502665448, 182572087069, 184502143786, 184660428839, 186067312716,
  186148626357, 189145261370, 189290087463, 189635788076, 189728698549, 193207992428, 193312216845, 193780016518,
  193910912187, 196783830884, 196899097901, 198406727210, 198523264715, 200363212532, 200489261669, 203025691678,
  203127482711, 203946050196, 204082631189, 207532260236, 207637190094, 207679132461, 207723881987, 211121762336]
def part4 : List Nat := [211278694261, 212241486074, 212312758443, 214714479332, 214881248013, 216838828030, 216894389763, 218310337036,
  218486727641, 221429450350, 221469036963, 221909264068, 222095069465, 225511191732, 225706212061, 226013574518,
  226036945755, 229116053860, 229320096165, 230591410070, 230598347763, 232723786676, 232936664565, 236334328700,
  236555862001, 239947620612, 240177635069, 243563605160, 243801932153, 247182227048, 247428703321, 250803432856,
  251057900265, 254427170944, 254689476221, 258053391380, 258323385905, 261682045844, 261959585449, 265313087572]
def part5 : List Nat := [265598032325, 268946471276, 269238685317, 272582153088, 272881504437, 276220090500, 276526450901, 279860242284,
  280173487049, 283502568472, 283822576329, 287147030276, 287473683233, 290793590052, 291126773261, 294442211248,
  294781812889, 298092858364, 298438769521, 301745496904, 302097611449, 305400093356, 305758307845, 309056615116,
  309420828693, 312715030496, 313085144789, 316375308656, 316751227689, 320037419592, 320419049697, 323701334088,
  324088583825, 327367023712, 327759803785, 331034460756, 331432683941, 334703618240, 335107199309, 338374469860]
def part6 : List Nat := [338783325517, 342046989980, 342461038797, 345721153608, 346140315953, 349396936368, 349821134357, 353074314480,
  353503471909, 356753264740, 357187307041, 360433764504, 360872618685, 364115791668, 364559386257, 367799324644,
  368247589657, 371484342352, 371937209233, 375170824196, 375628225785, 378858750060, 379320620533, 382548100272,
  383014375117, 386238855612, 386709471589, 389930997288, 390405892377, 393624506920, 394103620301, 397319366536,
  397802638541, 401015558548, 401502930641, 404713065752, 405204480481, 408411871304, 408907272289, 412111958728]
def part7 : List Nat := [412611290613, 415813311884, 416316520321, 419515914972, 420022946589, 423219752516, 423730554889, 426924809360,
  427439330989, 430631070656, 431149260937, 434338521848, 434860331061, 438047148680, 438572527949, 441756937176,
  442285838453, 445467873628, 446000249681, 449179944604, 449715748989, 452893136928, 453432323965, 456607437680,
  457149962437, 460322834184, 460868652457, 464039314004, 464588382305, 467756864936, 468309140473, 471475475008,
  472030915657, 475195132464, 475753696773, 478915825772, 479477472925, 482637543600, 483202233413, 486360274828]
def part8 : List Nat := [486927967733, 490084008532, 490654665561, 493808733988, 494382316761, 497534440656, 498110911361, 501261118188,
  501840439577, 504988756408, 505570891777, 508717345320, 509302258505, 512446875108, 513034530461, 516177336116,
  516767698505, 519908718848, 520501753637, 523641013980, 524236687025, 527374212336, 527972489965, 531108304896,
  531709153913, 534843282784, 535446670449, 538579137276, 539185031293, 542315859792, 542924228305, 546053441880,
  546664253469, 549791875240, 550405098893, 553531151692, 554146756817, 557271263188, 557889219601, 561012201816]
def part9 : List Nat := [561632479717, 564753959780, 565376529761, 568496529408, 569121362441, 572239903144, 572866970573, 575984073556,
  576613347085, 579729033320, 580360485017, 583474775220, 584108377501, 587221292164, 587857017781, 590968577148,
  591606399197, 594716623284, 595356515193, 598465423784, 599107359301, 602214971964, 602858925153, 605965261232,
  606611206473, 609716285092, 610364197069, 613468037148, 614117890841, 617220511096, 617872281785, 620973700712,
  621627363969, 624727599880, 625383131549, 628482202552, 629139578769, 632237502772, 632896699941, 635993494676]
def part10 : List Nat := [636654489465, 639750172468, 640412941817, 643507530440, 644172051545, 647265562964, 647931813273, 651024264488,
  651692221701, 654783629528, 655453271597, 658543652688, 659214957797, 662304328632, 662977275209, 666065652108,
  666740218809, 669827617924, 670503783641, 673590220964, 674267964809, 677353456172, 678032757481, 681117318568,
  681798156893, 684881803224, 685564158337, 688646905296, 689330757169, 692412619980, 693097948805, 696178942548,
  696865728713, 699945868336, 700634092429, 703713392724, 704403035537, 707481511160, 708172553673, 711250219156]
def part11 : List Nat := [711942642541, 715019512264, 715713297885, 718789386108, 719484515509, 722559836356, 723256291269, 726330858736,
  727028621061, 730102449020, 730801500845, 733874603036, 734574926621, 737647316672, 738348894441, 741420585852,
  742123400401, 745194406552, 745898440649, 748968774808, 749674011373, 752743686688, 753450108813, 756519138312,
  757226729241, 760295125856, 761003868985, 764071645524, 764781524413, 767848693576, 768559691929, 771626266316,
  772338367985, 775404360080, 776117549073, 779182971260, 779897231721, 782962096280, 783677412501, 786741731612]
def part12 : List Nat := [787458088021, 790521873764, 791239254929, 794302519284, 795020909909, 798083664756, 798803049685, 801865306812,
  802585671017, 805647442108, 806368770693, 809430067352, 810152345549, 813213179280, 813936392445, 816996774664,
  817720908285, 820780850312, 821505889997, 824565403072, 825291334553, 828350429816, 829077238945, 832135927464,
  832863600209, 835921892956, 836650415405, 839708323276, 840437681629, 843495215428, 844225396001, 847282566464,
  848013555685, 851070373448, 851802157861, 854858633496, 855591199745, 858647343736, 859380678581, 862436501340]
def part13 : List Nat := [863170591641, 866226103500, 866960936225, 870016147440, 870751709661, 873806630416, 874542909305, 877597549708,
  878334532545, 881388902628, 882126576785, 885180686512, 885919039461, 888972898728, 889711918041, 892765536664,
  893505210005, 896558597740, 897298912869, 900352079396, 901093024169, 904145979104, 904887541469, 907940294360,
  908682462353, 911735022680, 912477784429, 915530161612, 916273505337, 919325708728, 920069622725, 923121661612,
  923866134277, 926918017884, 927663037693, 930714775184, 931460330701, 934511931172, 935258011041, 938309483536]
def part14 : List Nat := [939056076481, 942107429984, 942854524813, 945905768240, 946653353845, 949704496060, 950452561413, 953503611216,
  954252145357, 957303111500, 958052103561, 961102994728, 961852433905, 964903258736, 965653134309, 968703901376,
  969454202697, 972504920524, 973255637025, 976306314080, 977057435257, 980108079956, 980859595377, 983910216088,
  984662115401, 987712720424, 988464993345, 991515590944, 992268227253, 995318825632, 996071815185, 999122422500,
  999875755217, 1002926379576, 1003680045449, 1006730694904, 1007484683985, 1010535366548, 1011289668957, 1014340392584]
def part15 : List Nat := [1015094998513, 1018145771112, 1018900670809, 1021951500248, 1022706684029, 1025757578120, 1026513036365, 1029564002880,
  1030319726025, 1033370772684, 1034126751237, 1037177885720, 1037934110241, 1040985340180, 1041741801289, 1044793134276,
  1045549822661, 1048601266236, 1049358172641, 1052409734304, 1053166849525, 1056218536740, 1056975851633, 1060027671808,
  1060785177293, 1063837137808, 1064594824853, 1067646933032, 1068404792669, 1071457055804, 1072215079109, 1075267504452,
  1076025682565, 1079078277320, 1079836601437, 1082889372772, 1083647834133, 1086700789180, 1087459379085, 1090512524928]
def part16 : List Nat := [1091271234725, 1094324578416, 1095083399513, 1098136948060, 1098895871909, 1101949632288, 1102708650389, 1105762629540,
  1106521733449, 1109575938268, 1110335119589, 1113389556932, 1114148807321, 1117203484016, 1117962795177, 1121017718012,
  1121777081689, 1124832257420, 1125591665413, 1128647100752, 1129406544909, 1132462246540, 1133221718749, 1136277693320,
  1137037185521, 1140093439644, 1140852943821, 1143909484072, 1144668992257, 1147725825180, 1148485329445, 1151542461552,
  1152301954017, 1155359391784, 1156118864609, 1159176614484, 1159936059877, 1162994128268, 1163753538481, 1166811931772]
def part17 : List Nat := [1167571299093, 1170630023628, 1171389340393, 1174448402492, 1175207661077, 1178267067024, 1179026259845, 1182086015892,
  1182845135409, 1185905247780, 1186664286493, 1189724761380, 1190483711829, 1193544555396, 1194303410161, 1197364628536,
  1198123380237, 1201184979528, 1201943620817, 1205005607096, 1205764130673, 1208826509988, 1209584908589, 1212647686948,
  1213405953345, 1216469136740, 1217227263745, 1220290858136, 1221048838597, 1224112849908, 1224870676709, 1227935110852,
  1228692776913, 1231757639760, 1232515138037, 1235580435436, 1236337758929, 1239403496700, 1240160638433, 1243226822372]
def part18 : List Nat := [1243983775409, 1247050411284, 1247807168729, 1250874262280, 1251630817261, 1254698374204, 1255454719893, 1258522745920,
  1259278875517, 1262347376288, 1263103283029, 1266172264188, 1266927941341, 1269997408500, 1270752849365, 1273822808112,
  1274578006029, 1277648461928, 1278403410257, 1281474368848, 1282229060993, 1285300527788, 1286054957181, 1289126937676,
  1289881097773, 1292953597432, 1293707481733, 1296780506004, 1297534108025, 1300607662328, 1301360975629, 1304435065360,
  1305188083529, 1308262714056, 1309015430709, 1312090607388, 1312843016169, 1315918744332, 1316670838913, 1319747123860]
def part19 : List Nat := [1320498897949, 1323575744972, 1324327192301, 1327404606652, 1328155720985, 1331233707912, 1331984483037, 1335063047756,
  1335813477497, 1338892625204, 1339642703401, 1342722439272, 1343472159809, 1346552488996, 1347301845773, 1350382773412,
  1351131760357, 1354213291560, 1354961902633, 1358044042492, 1358792271673, 1361875025260, 1362622866565, 1365706238932,
  1366453686393, 1369537682572, 1370284730253, 1373369355252, 1374115997245, 1377201256060, 1377947486481, 1381033384080,
  1381779197065, 1384865738404, 1385611128121, 1388698318136, 1389443278773, 1392531122372, 1393275648153, 1396364150232]
def part20 : List Nat := [1397108235393, 1400197400828, 1400941039633, 1404030873284, 1404774060025, 1407864566732, 1408607295717, 1411698480300,
  1412440745869, 1415532613132, 1416274409649, 1419366964372, 1420108286217, 1423201533176, 1423942374753, 1427036318692,
  1427776674441, 1430871320088, 1431611184457, 1434706536528, 1435445903993, 1438541967188, 1439280832249, 1442377611244,
  1443115968421, 1446213467880, 1446951311717, 1450049536284, 1450786861345, 1453885815648, 1454622616525, 1457722305176,
  1458458576473, 1461559004068, 1462294740413, 1465395911536, 1466131107581, 1469233026792, 1469967677209, 1473070349052]
def part21 : List Nat := [1473804448537, 1476907877544, 1477641420805, 1480745611496, 1481478593273, 1484583550140, 1485315965185, 1488421692712,
  1489153535801, 1492260038460, 1492991304389, 1496098586632, 1496829270209, 1499937336476, 1500667432541, 1503776287248,
  1504505790657, 1507615438212, 1508344343837, 1511454788636, 1512183091373, 1515294337788, 1516022032545, 1519134084944,
  1519861166653, 1522974029384, 1523700492993, 1526814170388, 1527540010869, 1530654507248, 1531379719585, 1534495039256,
  1535219618453, 1538335765704, 1539059706789, 1542176685900, 1542899983913, 1546017799140, 1546740449145, 1549859104744]
def part22 : List Nat := [1550581101813, 1553700602016, 1554421941245, 1557542290280, 1558262966785, 1561384168856, 1562104177761, 1565226237068,
  1565945573525, 1569068494244, 1569787153417, 1572910939720, 1573628916793, 1576753572832, 1577470863001, 1580596392920,
  1581312991405, 1584439399336, 1585155301361, 1588282591420, 1588997792241, 1592125968532, 1592840463409, 1595969530024,
  1596683314237, 1599813275260, 1600526344105, 1603657203600, 1604369552393, 1607501314412, 1608212938485, 1611345607068,
  1612056501765, 1615190080944, 1615900241625, 1619034735420, 1619744157457, 1622879569876, 1623588248661, 1626724583696]
def part23 : List Nat := [1627432514637, 1630569776272, 1631276954789, 1634415146996, 1635121568529, 1638260695260, 1638966355261, 1642106420472,
  1642811314401, 1645952322024, 1646656445369, 1649798399332, 1650501747585, 1653644651800, 1654347220473, 1657491078840,
  1658192863461, 1661337679876, 1662038675977, 1665184454316, 1665884657457, 1669031401592, 1669730807337, 1672878521124,
  1673577125053, 1676725812344, 1677423610053, 1680573274684, 1681270261785, 1684420907580, 1685117079689, 1688268710468,
  1688964063225, 1692116682792, 1692811211845, 1695964823996, 1696658525005, 1699813133524, 1700506002173, 1703661610832]
def part24 : List Nat := [1704353642805, 1707510255372, 1708201446369, 1711359066600, 1712049412341, 1715208043972, 1715897540185, 1719057186960,
  1719745829381, 1722906495020, 1723594279409, 1726755967624, 1727442889745, 1730605604244, 1731291659873, 1734455404356,
  1735140589285, 1738305367428, 1738989677465, 1742155492952, 1742838923905, 1746005780400, 1746688328101, 1749856229264,
  1750537889549, 1753706839028, 1754387607753, 1757557609180, 1758237482209, 1761408539224, 1762087512429, 1765259628644,
  1765937697917, 1769110876944, 1769788038181, 1772962283628, 1773638532737, 1776813848196, 1777489181101, 1780665570156]
def part25 : List Nat := [1781339982789, 1784517449016, 1785190937325, 1788369484288, 1789042044225, 1792221675484, 1792893303017, 1796074022128,
  1796744713233, 1799926523732, 1800596274401, 1803779179820, 1804447986049, 1807631989916, 1808299847721, 1811484953548,
  1812151858945, 1815338070244, 1816004019265, 1819191339536, 1819856328225, 1823044760956, 1823708785365, 1826898334044,
  1827561390237, 1830752058332, 1831414142385, 1834605933368, 1835267041361, 1838459958696, 1839120086721, 1842314133852,
  1842973278021, 1846168458396, 1846826614817, 1850022931868, 1850680096669, 1853877553828, 1854533723141, 1857732323824]
def part26 : List Nat := [1858387493797, 1861587241420, 1862241408205, 1865442306172, 1866095465933, 1869297517640, 1869949666549, 1873152875388,
  1873804009629, 1877008378984, 1877658494749, 1880864027992, 1881513121485, 1884719821988, 1885367889417, 1888575760540,
  1889222798125, 1892431843220, 1893077847193, 1896288069612, 1896933036209, 1900144439288, 1900788364761, 1904000951828,
  1904643832433, 1907857606820, 1908499438825, 1911714403848, 1912355183521, 1915571342492, 1916211066125, 1919428422348,
  1920067086229, 1923285643000, 1923923243433, 1927143004048, 1927779537341, 1931000505084, 1931635967557, 1934858145704]
def part27 : List Nat := [1935492533681, 1938715925504, 1939349235325, 1942573844088, 1943206072097, 1946431901060, 1947063043605, 1950290096016,
  1950920149465, 1954148428572, 1954777389289, 1958006898332, 1958634762697, 1961865504908, 1962492269301, 1965724247908,
  1966349908725, 1969583126944, 1970207680593, 1973442141640, 1974065584525, 1977301291608, 1977923620145, 1981160576468,
  1981781787085, 1985019995840, 1985640084969, 1988879549344, 1989498513429, 1992739236612, 1993357072097, 1996599057268,
  1997215760609, 2000459010936, 2001074578601, 2004319097248, 2004933525705, 2008179315832, 2008792601565, 2012039666328]
def part28 : List Nat := [2012651805817, 2015900148372, 2016511138109, 2019760761592, 2020370598085, 2023621505628, 2024230185385, 2027482380128,
  2028089899657, 2031343384724, 2031949740553, 2035204519068, 2035809707725, 2039065782800, 2039669800821, 2042927175564,
  2043530019493, 2046788697012, 2047390363401, 2050650346796, 2051250832201, 2054512124560, 2055111425549, 2058374029964,
  2058972143109, 2062236062660, 2062832984533, 2066098222304, 2066693949497, 2069960508556, 2070555037653, 2073822921072,
  2074416248673, 2077685459512, 2078277582225, 2081548123540, 2082139037977, 2085410912824, 2086000615597, 2089273827024]
def part29 : List Nat := [2089862314761, 2093136865808, 2093724135141, 2097000028844, 2097586076409, 2100863315800, 2101448138241, 2104726726352,
  2105310320317, 2108590260172, 2109172622317, 2112453916932, 2113035043917, 2116317696308, 2116897584805, 2120181597980,
  2120760244657, 2124045621620, 2124623023165, 2127909766916, 2128485920009, 2131774033544, 2132348934877, 2135638421188,
  2136212067461, 2139502929532, 2140075317449, 2143367558260, 2143938684537, 2147232307064, 2147802168409, 2151097175628,
  2151665768761, 2154962163640, 2155529485297, 2158827270800, 2159393317701, 2162692496788, 2163257265681, 2166557841308]
def part30 : List Nat := [2167121328933, 2170423304048, 2170985507157, 2174288884708, 2174849800057, 2178154582988, 2178714207329, 2182020398580,
  2182578728689, 2185886331188, 2186443363829, 2189752380516, 2190308112469, 2193618546264, 2194172974309, 2197484828136,
  2198037949061, 2201351225836, 2201903036433, 2205217739076, 2205768236141, 2209084367560, 2209633547897, 2212951110996,
  2213498971413, 2216817969092, 2217364506409, 2220684941568, 2221230152593, 2224552028132, 2225095909689, 2228419228496,
  2228961777417, 2232286542380, 2232827755497, 2236153969496, 2236693843645, 2240021509564, 2240560041589, 2243889162304]
def part31 : List Nat := [2244426349049, 2247756927432, 2248292765749, 2251624804672, 2252159291421, 2255492793748, 2256025925789, 2259360894376,
  2259892668577, 2263229106288, 2263759519521, 2267097429208, 2267626478345, 2270965862864, 2271493544785, 2274834406980,
  2275360718573, 2278703061288, 2279227999441, 2282571825520, 2283095387125, 2286440699404, 2286962881361, 2290309682676,
  2290830481881, 2294178775064, 2294698188433, 2298047976308, 2298566000745, 2301917286140, 2302433918565, 2305786704300,
  2306301941633, 2309656230524, 2310170069689, 2313525864552, 2314038302473, 2317395606124, 2317906639737, 2321265454984]
def part32 : List Nat := [2321775081221, 2325135410868, 2325643626673, 2329005473524, 2329512275841, 2332875642692, 2333381028473, 2336745918120,
  2337249884317, 2340616299556, 2341118843121, 2344486786744, 2344987904641, 2348357379436, 2348857068629, 2352228077380,
  2352726334837, 2356098880324, 2356595703017, 2359969788020, 2360465172925, 2363840800224, 2364334744321, 2367711916688,
  2368204416957, 2371583137164, 2372074190597, 2375454461404, 2375944064993, 2379325889176, 2379814039913, 2383197420224,
  2383684115109, 2387069054316, 2387554290349, 2390940791208, 2391424565397, 2394812630656, 2395294940009, 2398684572428]
def part33 : List Nat := [2399165413957, 2402556616284, 2403035987001, 2406428761980, 2406906658913, 2410301009292, 2410777429457, 2414173357976,
  2414648298405, 2418045807800, 2418519265517, 2421918358528, 2422390330573, 2425791009932, 2426261493341, 2429663761780,
  2430132753589, 2433536613840, 2434004111093, 2437409565884, 2437875565625, 2441282617680, 2441747116961, 2445155769000,
  2445618764873, 2449029019620, 2449490509141, 2452902369312, 2453362349541, 2456775817852, 2457234285849, 2460649365016,
  2461106317845, 2464523010576, 2464978445309, 2468396754312, 2468850668017, 2472270596004, 2472722985757, 2476144535428]
def part34 : List Nat := [2476595398309, 2480018572368, 2480467905449, 2483892706600, 2484340506969, 2487766937908, 2488213202649, 2491641266072,
  2492085992277, 2495515690876, 2495958875637, 2499390212104, 2499831852513, 2503264829544, 2503704922697, 2507139542980,
  2507578085977, 2511014352192, 2511451342141, 2514889256976, 2515324690977, 2518764257120, 2519198132277, 2522639352404,
  2523071665837, 2526514542624, 2526945291441, 2530389827572, 2530819008889, 2534265207036, 2534692817973, 2538140680808,
  2538566718485, 2542016248680, 2542440710221, 2545891910448, 2546314792981, 2549767665904, 2550188966553, 2553643514844]
def part35 : List Nat := [2554063230745, 2557519457064, 2557937585349, 2561395492360, 2561812030165, 2565271620532, 2565686564993, 2569147841376,
  2569561189633, 2573024154688, 2573435903885, 2576900560272, 2577310707557, 2580777057924, 2581185600441, 2584653647452,
  2585060582349, 2588530328648, 2588935653085, 2592407101324, 2592810812449, 2596283965276, 2596686060245, 2600160920312,
  2600561396285, 2604037966236, 2604436820373, 2607915102852, 2608312332317, 2611792329968, 2612187931925, 2615669647388,
  2616063619005, 2619547054920, 2619939393369, 2623424552376, 2623815254821, 2627302139560, 2627691203181, 2631179816284]
def part36 : List Nat := [2631567238253, 2635057582360, 2635443359853, 2638935437596, 2639319567789, 2642813381804, 2643195861881, 2646691414796,
  2647072241941, 2650569536384, 2650948707785, 2654447746384, 2654825259225, 2658326044612, 2658701896077, 2662204430880,
  2662578618161, 2666082905004, 2666455425293, 2669961466800, 2670332317289, 2673840116084, 2674209293973, 2677718852676,
  2678086355161, 2681597676392, 2681963500669, 2685476587056, 2685840730325, 2689355584480, 2689718043945, 2693234668488,
  2693595441353, 2697113838900, 2697472922373, 2700993095540, 2701350486821, 2704872438224, 2705228134529, 2708751866784]
def part37 : List Nat := [2709105865317, 2712631381032, 2712983679009, 2716510980804, 2716861575433, 2720390665912, 2720739554413, 2724270436192,
  2724617615777, 2728150291464, 2728495759353, 2732030231556, 2732373984965, 2735910256296, 2736252292445, 2739790365508,
  2740130681621, 2743670559024, 2744009152321, 2747550836668, 2747887704381, 2751431198276, 2751766337621, 2755311643676,
  2755645051881, 2759192172692, 2759523846993, 2763072785164, 2763402722781, 2766953480920, 2767281679089, 2770834259788,
  2771160715741, 2774715121608, 2775039832577, 2778596066212, 2778919029429, 2782477093432, 2782798306137, 2786358203104]
def part38 : List Nat := [2786677662529, 2790239395060, 2790557098445, 2794120669140, 2794436613721, 2798002025176, 2798316208197, 2801883463008,
  2802195881705, 2805764982476, 2806075634093, 2809646583412, 2809955465193, 2813528265656, 2813835374841, 2817410029052,
  2817715362889, 2821291873432, 2821595429165, 2825173798640, 2825475573517, 2829055804520, 2829355795789, 2832937890908,
  2833236095813, 2836820057648, 2837116473441, 2840702304580, 2840996928513, 2844584631552, 2844877460873, 2848467038400,
  2848758070365, 2852349524976, 2852638756833, 2856232091120, 2856519520125, 2860114736676, 2860400360081, 2863997461488]
def part39 : List Nat := [2864281276553, 2867880265408, 2868162269385, 2871763148280, 2872043338421, 2875646109948, 2875924483517, 2879529150264,
  2879805704513, 2883412269072, 2883687001261, 2887295466224, 2887568373613, 2891178741568, 2891449821413, 2895062094952,
  2895331344513, 2898945526224, 2899212942765, 2902829035240, 2903094616021, 2906712621848, 2906976364129, 2910596285900,
  2910858186945, 2914480027244, 2914740084317, 2918363845740, 2918622056101, 2922247741236, 2922504102153, 2926131713588,
  2926386222321, 2930015762648, 2930268416461, 2933899888272, 2934150684429, 2937784090312, 2938033026081, 2941668368628]
def part40 : List Nat := [2941915441269, 2945552723068, 2945797929853, 2949437153500, 2949680491689, 2953321659768, 2953563126637, 2957206241740,
  2957445834545, 2961090899264, 2961328615281, 2964975632208, 2965211468697, 2968860440424, 2969094394653, 2972745323772,
  2972977393013, 2976630282112, 2976860463633, 2980515315308, 2980743606369, 2984400423212, 2984626821089, 2988285605692,
  2988510107653, 2992170862608, 2992393465917, 2996056193820, 2996276895749, 2999941599192, 3000160397005, 3003827078584,
  3004043969553, 3007712631860, 3007927613253, 3011598258888, 3011811327973, 3015483959524, 3015695113573, 3019369733640]
def part41 : List Nat := [3019578969917, 3023255581096, 3023462896873, 3027141501760, 3027346894301, 3031027495496, 3031230962073, 3034913562168,
  3035115100049, 3038799701648, 3038999308101, 3042685913800, 3042883586093, 3046572198492, 3046767933893, 3050458555592,
  3050652351369, 3054344984964, 3054536838385, 3058231486484, 3058421394817, 3062118060016, 3062306020525, 3066004705432,
  3066190715389, 3069891422600, 3070075479269, 3073778211392, 3073960312037, 3077665071676, 3077845213565, 3081552003328,
  3081730183729, 3085439006212, 3085615222389, 3089326080208, 3089500329425, 3093213225184, 3093385504709, 3097100441012]
def part42 : List Nat := [3097270748109, 3100987727568, 3101156059497, 3104875084724, 3105041438753, 3108762512352, 3108926885745, 3112650010328,
  3112812400345, 3116537578532, 3116697982433, 3120425216828, 3120583631881, 3124312925100, 3124469348565, 3128200703224,
  3128355132357, 3132088551072, 3132240983137, 3135976468520, 3136126900777, 3139864455452, 3140012885157, 3143752511736,
  3143898936153, 3147640637256, 3147785053641, 3151528831888, 3151671237497, 3155417095512, 3155557487601, 3159305428008,
  3159443803833, 3163193829248, 3163330186069, 3167082299120, 3167216634189, 3170970837504, 3171103148073, 3174859444272]
def part43 : List Nat := [3174989727597, 3178748119312, 3178876372645, 3182636862504, 3182763083093, 3186525673728, 3186649858829, 3190414552868,
  3190536699725, 3194303499800, 3194423605669, 3198192514416, 3198310576541, 3202081596592, 3202197612221, 3205970746212,
  3206084712597, 3209859963164, 3209971877545, 3213749247324, 3213859106949, 3217638598584, 3217746400697, 3221528016828,
  3221633758669, 3225417501936, 3225521180749, 3229307053796, 3229408666825, 3233196672296, 3233296216777, 3237086357320,
  3237183830493, 3240976108752, 3241071507853, 3244865926484, 3244959248753, 3248755810400, 3248847053069, 3252645760384]
def part44 : List Nat := [3252734920697, 3256535776328, 3256622851513, 3260425858124, 3260510845409, 3264316005652, 3264398902273, 3268206218804,
  3268287021993, 3272096497472, 3272175204457, 3275986841544, 3276063449549, 3279877250904, 3279951757165, 3283767725452,
  3283840127185, 3287658265072, 3287728559505, 3291548869656, 3291617054013, 3295439539096, 3295505610593, 3299330273280,
  3299394229145, 3303221072104, 3303282909553, 3307111935456, 3307171651709, 3311002863236, 3311060455501, 3314893855328,
  3314949320825, 3318784911628, 3318838247573, 3322676032028, 3322727235633, 3326567216428, 3326616284901, 3330458464712]
def part45 : List Nat := [3330505395265, 3334349776784, 3334394566621, 3338241152528, 3338283798861, 3342132591852, 3342173091877, 3346024094640,
  3346062445565, 3349915660792, 3349951859821, 3353807290200, 3353841334533, 3357698982768, 3357730869601, 3361590738384,
  3361620464913, 3365482556952, 3365510120373, 3369374438364, 3369399835873, 3373266382520, 3373289611305, 3377158389312,
  3377179446569, 3381050458648, 3381069341561, 3384942590416, 3384959296173, 3388834784520, 3388849310309, 3392727040860,
  3392739383861, 3396619359328, 3396629516725, 3400511739832, 3400519708805, 3404404182268, 3404409959993, 3408296686532]
def part46 : List Nat := [3408300270189, 3412189252532, 3412190639293, 3416081067201, 3416081880164, 3419971553809, 3419974569328, 3423862099025,
  3423867319924, 3427752702745, 3427760131860, 3431643364865, 3431653005032, 3435534085289, 3435545939344, 3439424863913,
  3439438934700, 3443315700641, 3443331990996, 3447206595377, 3447225108140, 3451097548013, 3451118286036, 3454988558461,
  3455011524584, 3458879626613, 3458904823692, 3462770752377, 3462798183256, 3466661935653, 3466691603192, 3470553176341,
  3470585083392, 3474444474349, 3474478623768, 3478335829573, 3478372224224, 3482227241925, 3482265884664, 3486118711297]
def part47 : List Nat := [3486159604996, 3490010237605, 3490053385124, 3493901820741, 3493947224956, 3497793460621, 3497841124392, 3501685157137,
  3501735083348, 3505576910205, 3505629101724, 3509468719721, 3509523179428, 3513360585597, 3513417316368, 3517252507733,
  3517311512456, 3521144486033, 3521205767596, 3525036520413, 3525100081692, 3528928610769, 3528994454660, 3532820757009,
  3532888886408, 3536712959045, 3536783376840, 3540605216777, 3540677925868, 3544497530117, 3544572533404, 3548389898969,
  3548467199352, 3552282323241, 3552361923628, 3556174802841, 3556256706136, 3560067337677, 3560151546792, 3563959927661]
def part48 : List Nat := [3564046445508, 3567852572697, 3567941402188, 3571745272693, 3571836416748, 3575638027557, 3575731489096, 3579530837205,
  3579626619152, 3583423701537, 3583521806816, 3587316620469, 3587417052012, 3591209593913, 3591312354644, 3595102621769,
  3595207714628, 3598995703957, 3599103131876, 3602888840381, 3602998606304, 3606782030957, 3606894137824, 3610675275593,
  3610789726348, 3614568574197, 3614685371792, 3618461926685, 3618581074068, 3622355332969, 3622476833096, 3626248792957,
  3626372648780, 3630142306561, 3630268521048, 3634035873697, 3634164449804, 3637929494277, 3638060434968, 3641823168209]
def part49 : List Nat := [3641956476460, 3645716895409, 3645852574188, 3649610675793, 3649748728072, 3653504509269, 3653644938028, 3657398395749,
  3657541203972, 3661292335153, 3661437525820, 3665186327393, 3665333903492, 3669080372381, 3669230336904, 3672974470033,
  3673126825972, 3676868620261, 3677023370616, 3680762822985, 3680919970752, 3684657078113, 3684816626300, 3688551385565,
  3688713337176, 3692445745253, 3692610103296, 3696340157097, 3696506924588, 3700234621009, 3700403800964, 3704129136905,
  3704300732344, 3708023704701, 3708197718648, 3711918324317, 3712094759800, 3715812995665, 3715991855712, 3719707718665]
def part50 : List Nat := [3719889006308, 3723602493233, 3723786211512, 3727497319285, 3727683471240, 3731392196737, 3731580785412, 3735287125513,
  3735478153956, 3739182105521, 3739375576784, 3743077136685, 3743273053824, 3746972218925, 3747170584992, 3750867352153,
  3751068170220, 3754762536289, 3754965809416, 3758657771257, 3758863502516, 3762553056969, 3762761249432, 3766448393349,
  3766659050096, 3770343780317, 3770556904424, 3774239217785, 3774454812340, 3778134705681, 3778352773768, 3782030243921,
  3782250788636, 3785925832421, 3786148856864, 3789821471109, 3790046978372, 3793717159897, 3793945153092, 3797612898713]
def part51 : List Nat := [3797843380944, 3801508687477, 3801741661852, 3805404526105, 3805639995744, 3809300414517, 3809538382544, 3813196352641,
  3813436822176, 3817092340397, 3817335314564, 3820988377701, 3821233859636, 3824884464481, 3825132457320, 3828780600657,
  3829031107540, 3832676786149, 3832929810220, 3836573020881, 3836828565288, 3840469304773, 3840727372672, 3844365637753,
  3844626232296, 3848262019737, 3848525144092, 3852158450653, 3852424107980, 3856054930425, 3856323123896, 3859951458969,
  3860222191760, 3863848036217, 3864121311504, 3867744662089, 3868020483056, 3871641336509, 3871919706344, 3875538059401]
def part52 : List Nat := [3875818981296, 3879434830689, 3879718307840, 3883331650297, 3883617685904, 3887228518149, 3887517115420, 3891125434169,
  3891416596316, 3895022398289, 3895316128516, 3898919410425, 3899215711960, 3902816470505, 3903115346572, 3906713578453,
  3907015032280, 3910610734201, 3910914769016, 3914507937665, 3914814556712, 3918405188777, 3918714395300, 3922302487465,
  3922614284704, 3926199833649, 3926514224860, 3930097227257, 3930414215700, 3933994668217, 3934314257152, 3937892156457,
  3938214349148, 3941789691901, 3942114491624, 3945687274477, 3946014684504, 3949584904109, 3949914927728, 3953482580729]
def part53 : List Nat := [3953815221224, 3957380304261, 3957715564924, 3961278074637, 3961615958760, 3965175891777, 3965516402668, 3969073755617,
  3969416896580, 3972971666081, 3973317440428, 3976869623097, 3977218034148, 3980767626593, 3981118677668, 3984665676497,
  3985019370924, 3988563772741, 3988920113856, 3992461915249, 3992820906388, 3996360103953, 3996721748460, 4000258338785,
  4000622640008, 4004156619665, 4004523580960, 4008054946533, 4008424571256, 4011953319309, 4012325610832, 4015851737929,
  4016226699620, 4019750202321, 4020127837552, 4023648712413, 4024029024572, 4027547268137, 4027930260608, 4031445869425]
def part54 : List Nat := [4031831545600, 4035344516201, 4035732879484, 4039243208401, 4039634262196, 4043141945957, 4043535693668, 4047040728793,
  4047437173844, 4050939556845, 4051338702652, 4054838430045, 4055240280036, 4058737348321, 4059141905928, 4062636311605,
  4063043580268, 4066535319829, 4066945302996, 4070434372921, 4070847074044, 4074333470821, 4074748893348, 4078232613453,
  4078650760856, 4082131800753, 4082552676496, 4086031032649, 4086454640212, 4089930309081, 4090356651940, 4093829629973,
  4094258711620, 4097728995261, 4098160819188, 4101628404881, 4102062974584, 4105527858761, 4105965177752, 4109427356833]
def part55 : List Nat := [4109867428620, 4113326899037, 4113769727140, 4117226485297, 4117672073244, 4121126115553, 4121574466872, 4125025789737,
  4125476907964, 4128925507781, 4129379396464, 4132825269621, 4133281932308, 4136725075189, 4137184515440, 4140624924417,
  4141087145796, 4144524817245, 4144989823316, 4148424753601, 4148892547948, 4152324733421, 4152795319628, 4156224756645,
  4156698138296, 4160124823197, 4160601003900, 4164024933021, 4164503916372, 4167925086049, 4168406875660, 4171825282217,
  4172309881704, 4175725521453, 4176212934448, 4179625803701, 4180116033828, 4183526128893, 4184019179796, 4187426496965]
def part56 : List Nat := [4187922372284, 4191326907849, 4191825611240, 4195227361485, 4195728896608, 4199127857809, 4199632228332, 4203028396753,
  4203535606348, 4206928978253, 4207439030604, 4210829602253, 4211342501044, 4214730268677, 4215246017612, 4218630977473,
  4219149580248, 4222531728569, 4223053188900, 4226432521909, 4226956843508, 4230333357421, 4230860544020, 4234234235049,
  4234764290376, 4238135154725, 4238668082524, 4242036116389, 4242571920408, 4245937119977, 4246475803972, 4249838165429,
  4250379733164, 4253739252681, 4254283707924, 4257640381665, 4258187728200, 4261541552325, 4262091793936, 4265442764597]
def part57 : List Nat := [4265995905080, 4269344018421, 4269900061580, 4273245313729, 4273804263372, 4277146650465, 4277708510412, 4281048028561,
  4281612802640, 4284949447961, 4285517140008, 4288850908601, 4289421522456, 4292752410421, 4293325949936, 4296653953357,
  4297230422392, 4300555537349, 4301134939772, 4304457162337, 4305039502020, 4308358828257, 4308944109088, 4312260535049,
  4312848760920, 4316162282653, 4316753457464, 4320064071005, 4320658198672, 4323965900049, 4324562984484, 4327867769721,
  4328467814856, 4331769679965, 4332372689728, 4335671630713, 4336277609056, 4339573621913, 4340182572784, 4343475653497]
def part58 : List Nat := [4344087580860, 4347377725409, 4347992633232, 4351279837589, 4351897729856, 4355181989977, 4355802870672, 4359084182513,
  4359708055636, 4362986415137, 4363613284696, 4366888687785, 4367518557796, 4370791000405, 4371423874892, 4374693352933,
  4375329235928, 4378595745313, 4379234640860, 4382498177481, 4383140089632, 4386400649381, 4387045582200, 4390303160953,
  4390951118512, 4394205712137, 4394856698516, 4398108302877, 4398762322168, 4402010933109, 4402667989412, 4405913602781,
  4406573700204, 4409816311829, 4410479454492, 4413719060197, 4414385252228, 4417621847825, 4418291093364, 4421524674657]
def part59 : List Nat := [4422196977852, 4425427540633, 4426102905644, 4429330445693, 4430008876688, 4433233389781, 4433914890940, 4437136372841,
  4437820948352, 4441039394809, 4441727048872, 4444942455633, 4445633192456, 4448845555253, 4449539379056, 4452748693613,
  4453445608624, 4456651870649, 4457351881116, 4460555086313, 4461258196480, 4464458340537, 4465164554668, 4468361633273,
  4469070955640, 4472264964461, 4472977399344, 4476168334041, 4476883885732, 4480071741957, 4480790414764, 4483975188153,
  4484696986388, 4487878672573, 4488603600564, 4491782195153, 4492510257240, 4495685755849, 4496416956372, 4499589354593]
def part60 : List Nat := [4500323697912, 4503492991333, 4504230481820, 4507396666009, 4508137308048, 4511300378569, 4512044176552, 4515204128957,
  4515951087284, 4519107917109, 4519858040200, 4523011742977, 4523765035252, 4526915606501, 4527672072404, 4530819507625,
  4531579151604, 4534723446297, 4535486272812, 4538627422453, 4539393435980, 4542531436045, 4543300641068, 4546435487009,
  4547207888024, 4550339575297, 4551115176816, 4554243700849, 4555022507392, 4558147863609, 4558929879708, 4562052063525,
  4562837293724, 4565956300537, 4566744749396, 4569860574593, 4570652246684, 4573764885633, 4574559785536, 4577669233609]
def part61 : List Nat := [4578467365920, 4581573618457, 4582374987784, 4585478040129, 4586282651092, 4589382498569, 4590190355796, 4593286993717,
  4594098101860, 4597191525521, 4598005889236, 4601096093925, 4601913717884, 4605000698877, 4605821587768, 4608905340321,
  4609729498836, 4612810018201, 4613637451052, 4616714732461, 4617545444372, 4620619483049, 4621453478760, 4624524269909,
  4625361554168, 4628429092989, 4629269670564, 4632333952229, 4633177827896, 4636238847581, 4637086026128, 4640143778985,
  4640994265224, 4644048746389, 4644902545136, 4647953749741, 4648810865832, 4651858788981, 4652719227264, 4655763864061]
def part62 : List Nat := [4656627629392, 4659668974925, 4660536072184, 4663574121517, 4664444555592, 4667479303785, 4668353079580, 4671384521677,
  4672261644108, 4675289775133, 4676170249140, 4679195064101, 4680078894628, 4683100388533, 4683987580544, 4687005748369,
  4687896306840, 4690911143557, 4691805073480, 4694816574041, 4695713880428, 4698722039773, 4699622727644, 4702627540697,
  4703531615092, 4706533076757, 4707440542728, 4710438647901, 4711349510516, 4714344254077, 4715258518420, 4718249895229,
  4719167566400, 4722155571305, 4723076654420, 4726061282253, 4726985782444, 4729967028017, 4730894950432, 4733872808545]
def part63 : List Nat := [4734804158348, 4737778623785, 4738713406152, 4741684473685, 4742622693812, 4745590358185, 4746532021288, 4749496277241,
  4750441388544, 4753402230793, 4754350795544, 4757308218793, 4758260242252, 4761214241185, 4762169728628, 4765120297913,
  4766079254640, 4769026388933, 4769988820252, 4772932514181, 4773898425428, 4776838673613, 4777808070132, 4780744867173,
  4781717754324, 4784651094809, 4785627477976, 4788557356469, 4789537241052, 4792463652097, 4793447043512, 4796369981641,
  4797356885320, 4800276345053, 4801266766452, 4804182742273, 4805176686860, 4808089173257, 4809086646520, 4811995637945]
def part64 : List Nat := [4812996645392, 4815902136285, 4816906683440, 4819808668229, 4820816760640, 4823715233725, 4824726876948, 4827621832713,
  4828637032332, 4831528465145, 4832547226760, 4835435130973, 4836457460204, 4839341830137, 4840367732620, 4843248562589,
  4844278043984, 4847155328277, 4848188394256, 4851062127145, 4852098783408, 4854968959141, 4856009211408, 4858875824217,
  4859919678220, 4862782722317, 4863830183812, 4866689653393, 4867740728152, 4870596617385, 4871651311212, 4874503614249,
  4875561932952, 4878410643925, 4879472593348, 4882317706369, 4883383292368, 4886224801521, 4887294029976, 4890131929337]
def part65 : List Nat := [4891204806140, 4894039089753, 4895115620836, 4897946282729, 4899026474024, 4901853508205, 4902937365680, 4905760766133,
  4906848295772, 4909668056461, 4910759264268, 4913575379133, 4914670271140, 4917482734097, 4918581316356, 4921390121305,
  4922492399884, 4925297540701, 4926403521696, 4929204992233, 4930314681764, 4933112475853, 4934225880056, 4937019991505,
  4938137116544, 4940927539137, 4942048391200, 4944835118697, 4945959703992, 4948742730133, 4949871054892, 4952650373393,
  4953782443868, 4956558048425, 4957693870900, 4960465755177, 4961605335952, 4964373493593, 4965516839000, 4968281263629]
def part66 : List Nat := [4969428380016, 4972189065225, 4973339958968, 4976096898333, 4977251575832, 4980004762897, 4981163230580, 4983912658869,
  4985074923180, 4987820586193, 4988986653612, 4991728544817, 4992898421844, 4995636534693, 4996810227848, 4999544555765,
  5000722071604, 5003452607981, 5004633953080, 5007360691285, 5008545872248, 5011268805633, 5012457829088, 5015176950965,
  5016369823572, 5019085127233, 5020281855668, 5022993334381, 5024193925360, 5026901572361, 5028106032616, 5030809841117,
  5032018177408, 5034718140593, 5035930359720, 5038626470745, 5039842579520, 5042534831513, 5043754836788, 5046443222849]
def part67 : List Nat := [5047667131496, 5050351644697, 5051579463620, 5054260097009, 5055491833136, 5058168579725, 5059404240020, 5062077092797,
  5063316684248, 5065985636173, 5067229165796, 5069894209793, 5071141684640, 5073802813613, 5075054240760, 5077711447577,
  5078966834132, 5081620111629, 5082879464728, 5085528805721, 5086792132532, 5089437529793, 5090704837520, 5093346283797,
  5094617579664, 5097255067677, 5098530358948, 5101163881385, 5102443175352, 5105072724861, 5106356028844, 5108981598053,
  5110268919412, 5112890500909, 5114181847032, 5116799433377, 5118094811680, 5120708395401, 5122007813340, 5124617386929]
def part68 : List Nat := [5125920851988, 5128526407901, 5129833927604, 5132435458273, 5133747040168, 5136344537985, 5137660189660, 5140253646985,
  5141573376060, 5144162785221, 5145486599348, 5148071952633, 5149399859504, 5151981149173, 5153313156508, 5155890374781,
  5157226490344, 5159799629405, 5161139860992, 5163708912993, 5165053268432, 5167618225493, 5168966712648, 5171527566841,
  5172880193620, 5175436936989, 5176793711332, 5179346335881, 5180707265760, 5183255763461, 5184620856896, 5187165219677,
  5188534484716, 5191074704469, 5192448149204, 5194984217785, 5196361850344, 5198893759573, 5200275588120, 5202803329773]
def part69 : List Nat := [5204189362516, 5206712928329, 5208103173512, 5210622555189, 5212017021100, 5214532210297, 5215930905256, 5218441893593,
  5219844825972, 5222351605025, 5223758783224, 5226261344537, 5227672777004, 5230171112073, 5231586807300, 5234080907577,
  5235500874088, 5237990730989, 5239414977360, 5241900582253, 5243329117104, 5245810461317, 5247243293300, 5249720368121,
  5251157505940, 5253630302609, 5255071755012, 5257540264725, 5258986040496, 5261450254409, 5262900362384, 5265360271609,
  5266814720668, 5269270316261, 5270729115328, 5273180388309, 5274643546356, 5277090487701, 5278558013740, 5281000614373]
def part70 : List Nat := [5282472517468, 5284910768269, 5286387057532, 5288820949329, 5290301633920, 5292731157497, 5294216246624, 5296641392717,
  5298130895628, 5300551654925, 5302045580924, 5304461944065, 5305960302508, 5308372260077, 5309875060364, 5312282602901,
  5313789854488, 5316192972481, 5317704684868, 5320103368753, 5321619551496, 5324013791661, 5325534454368, 5327924241145,
  5329449393476, 5331834717141, 5333364368808, 5335745219597, 5337279380360, 5339655748441, 5341194428124, 5343566303621,
  5345109512096, 5347476885073, 5349024632268, 5351387492733, 5352939788632, 5355298126545, 5356854981192, 5359208786445]
def part71 : List Nat := [5360770209932, 5363119472373, 5364685474856, 5367030184265, 5368600775952, 5370940922057, 5372516113224, 5374851685689,
  5376431486660, 5378762475101, 5380346896264, 5382673290225, 5384262342032, 5386584130997, 5388177823956, 5390494997361,
  5392093342044, 5394405889245, 5396008896284, 5398316806589, 5399924486680, 5402227749329, 5403840113232, 5406138717397,
  5407755775936, 5410049710737, 5411671474792, 5413960729273, 5415587209804, 5417871772945, 5419502980968, 5421782841685,
  5423418788292, 5425693935433, 5427334631768, 5429605054117, 5431250511408, 5433516197669, 5435166427208, 5437427366029]
def part72 : List Nat := [5439082379172, 5441338559121, 5442998367304, 5445249776885, 5446914391604, 5449161019249, 5450830452084, 5453072286149,
  5454746548744, 5456983577509, 5458662681584, 5460894893265, 5462578850620, 5464806233349, 5466495055852, 5468717597689,
  5470411297284, 5472628986217, 5474327574932, 5476540398861, 5478243888792, 5480451835545, 5482160238880, 5484363296209,
  5486076625204, 5488274780773, 5489993047772, 5492186289165, 5493909506588, 5496097821321, 5497826001672, 5500009377157,
  5501742533028, 5503920956605, 5505659100668, 5507832559593, 5509575704608, 5511744186045, 5513492344852, 5515655835889]
def part73 : List Nat := [5517409021420, 5519567509041, 5521325734324, 5523479205437, 5525242483576, 5527390924993, 5529159269192, 5531302667637,
  5533076091188, 5535214433289, 5536992949580, 5539126221873, 5540909844384, 5543038033313, 5544826775616, 5546949867525,
  5548743743292, 5550861724433, 5552660747436, 5554773603957, 5556577788064, 5558685506017, 5560494865196, 5562597430533,
  5564411978852, 5566509377421, 5568329129052, 5570421346601, 5572246315820, 5574333337993, 5576163539180, 5578245351509,
  5580080799152, 5582157387065, 5583998095760, 5586069444581, 5587915429032, 5589981523969, 5591832798992, 5593893625145]
def part74 : List Nat := [5595750205668, 5597805748017, 5599667649084, 5601717892505, 5603585129268, 5605630058517, 5607502646252, 5609542245965,
  5611420200064, 5613454454761, 5615337790736, 5617366684813, 5619255418300, 5621278936029, 5623173082784, 5625191208321,
  5627090784220, 5629103501597, 5631008522652, 5633015815757, 5634926298104, 5636928150713, 5638844110620, 5640840506369,
  5642761960236, 5644752882629, 5646679846984, 5648665279397, 5650597770908, 5652577696569, 5654515732044, 5656490134053,
  5658433730440, 5660402591753, 5662351766132, 5664315069557, 5666269839168, 5668227567373, 5670187949588, 5672140085093]
def part75 : List Nat := [5674106097440, 5676052622621, 5678024282768, 5679965179841, 5681942505620, 5683877756657, 5685860766048, 5687790352961,
  5689779064100, 5691702968641, 5693697399828, 5695615603589, 5697615773288, 5699528257697, 5701534184528, 5703440930849,
  5705452633604, 5707353622941, 5709371120576, 5711266333853, 5713289645504, 5715179063469, 5717208208440, 5719091811673,
  5721126809452, 5723004578349, 5725045448596, 5726917363381, 5728964125940, 5730830166641, 5732882841552, 5734742988013,
  5736801595492, 5738655827369, 5740720387836, 5742568684589, 5744639218648, 5746481559541, 5748558088004, 5750394452101]
def part76 : List Nat := [5752476995972, 5754307362137, 5756395942636, 5758220289517, 5760314928064, 5762133234113, 5764233952344, 5766046195781,
  5768153015548, 5769959174393, 5772072117764, 5773872169809, 5775991259076, 5777785181885, 5779910439572, 5781698210481,
  5783829659336, 5785611255449, 5787748918468, 5789524316653, 5791668217048, 5793437393933, 5795587555184, 5797350487145,
  5799506932964, 5801263596133, 5803426350496, 5805176720745, 5807345807876, 5809089860825, 5811265305208, 5813003016209,
  5815184842604, 5816916186741, 5819104420172, 5820829372253, 5823024038024, 5824742572577, 5826943696276, 5828655787541]
def part77 : List Nat := [5830863395044, 5832569016981, 5834783134452, 5836482260717, 5838702914620, 5840395518573, 5842622735676, 5844308790365,
  5846542597748, 5848222075913, 5850462500972, 5852135375029, 5854382445484, 5856048687521, 5858302431424, 5859962013201,
  5862222458928, 5863875351865, 5866142528152, 5867788703317, 5870062639244, 5871702067357, 5873982792352, 5875615443769,
  5877902987640, 5879528832349, 5881823225264, 5883442232881, 5885743505396, 5887355645145, 5889663828204, 5891269068917,
  5893584193864, 5895182503973, 5897504602548, 5899095950077, 5901425054448, 5903009406993, 5905345549744, 5906922874485]
def part78 : List Nat := [5909266088640, 5910836352301, 5913186671324, 5914749840193, 5917107298000, 5918663337909, 5921027968884, 5922576845181,
  5924948684188, 5926490361749, 5928869444128, 5930403887337, 5932790248932, 5934317421665, 5936711098832, 5938230964453,
  5940631994072, 5942144515405, 5944552934888, 5946058074233, 5948473921540, 5949971640625, 5952394954280, 5953885214273,
  5956316033380, 5957798794861, 5960237159112, 5961712382061, 5964158331756, 5965625975541, 5968079551604, 5969539574961,
  5972000818952, 5973453179969, 5975922134112, 5977366790209, 5979843497392, 5981280405313, 5983764909120, 5985194024905]
def part79 : List Nat := [5987686369636, 5989107648601, 5991607879280, 5993021276001, 5995529438412, 5996934906705, 5999451047392, 6000848540289,
  6003372706604, 6004762176325, 6007294416436, 6008675814377, 6011216177288, 6012589453989, 6015137989580, 6016503094693,
  6019059853736, 6020416736017, 6022981770200, 6024330377465, 6026903739432, 6028244018525, 6030825761904, 6032157658681,
  6034747838100, 6036071297393, 6038669968528, 6039984934109, 6042592153708, 6043898568249, 6046514394184, 6047812199225,
  6050436690516, 6051725826433, 6054359043280, 6055639449241, 6058281453080, 6059553066997, 6062203920536, 6063466679029]
def part80 : List Nat := [6066126446296, 6067380284645, 6070049031032, 6071293883125, 6073971675432, 6075207473721, 6077894380224, 6079121055665,
  6081817146156, 6083034628161, 6085739974008, 6086948190373, 6089662864596, 6090861741441, 6093585818756, 6094775280477,
  6097508837376, 6098688806549, 6101431921368, 6102602318693, 6105355071688, 6106515815909, 6109278289332, 6110429297145,
  6113201575344, 6114342761313, 6117124930808, 6118256207281, 6121048356860, 6122169633861, 6124971854696, 6126083039817,
  6128895425552, 6129996423857, 6132819070736, 6133909784625, 6136742791620, 6137823120709, 6140666589636, 6141736430621]
def part81 : List Nat := [6144590466296, 6145649712805, 6148514423188, 6149562965625, 6152438461976, 6153476187365, 6156362584428, 6157389376217,
  6160286792396, 6161302530277, 6164211087844, 6165215647537, 6168135472844, 6169128725873, 6172059949588, 6173041763045,
  6175984520404, 6176954756685, 6179909187756, 6180867704269, 6183833954276, 6184780603137, 6187758822748, 6188693450441,
  6191683796148, 6192606243165, 6195608877656, 6196518978081, 6199534070672, 6200431651745, 6203459378832, 6204344260469,
  6207384806052, 6208256800297, 6211310356536, 6212169266977, 6215236034812, 6216081655929, 6219161845784, 6219993962209]
def part82 : List Nat := [6223087794756, 6223906180461, 6227013887492, 6227818304877, 6230940130264, 6231730329141, 6234866529928, 6235642246345,
  6238793093996, 6239554048941, 6242719830724, 6243465728621, 6246646749228, 6247377276221, 6250573859600, 6251288681605,
  6254501173088, 6255199933485, 6258428702248, 6259111019245, 6262356461216, 6263021924721, 6266284465956, 6266932633893,
  6270212734636, 6270843128545, 6274141288072, 6274753387825, 6278070150296, 6278663387645, 6281999349308, 6282573099973,
  6285928918040, 6286482491817, 6289858895684, 6290391523949, 6293789329492, 6294300149077, 6297720277280, 6298208309325]
def part83 : List Nat := [6301651811112, 6302115932597, 6305584022704, 6306022927121, 6309517031912, 6309929173005, 6313451000500, 6313834508441,
  6317386156084, 6317738705765, 6321322837192, 6321641426401, 6325261587884, 6325542126249, 6329203391496, 6329439821929,
  6333150424928, 6333332336497, 6337110485892, 6337211872193]

/-- Encoded brackets in increasing order of their left ticks. -/
def stream : List Nat :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++
  part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++
  part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++
  part24 ++ part25 ++ part26 ++ part27 ++ part28 ++ part29 ++ part30 ++ part31 ++
  part32 ++ part33 ++ part34 ++ part35 ++ part36 ++ part37 ++ part38 ++ part39 ++
  part40 ++ part41 ++ part42 ++ part43 ++ part44 ++ part45 ++ part46 ++ part47 ++
  part48 ++ part49 ++ part50 ++ part51 ++ part52 ++ part53 ++ part54 ++ part55 ++
  part56 ++ part57 ++ part58 ++ part59 ++ part60 ++ part61 ++ part62 ++ part63 ++
  part64 ++ part65 ++ part66 ++ part67 ++ part68 ++ part69 ++ part70 ++ part71 ++
  part72 ++ part73 ++ part74 ++ part75 ++ part76 ++ part77 ++ part78 ++ part79 ++
  part80 ++ part81 ++ part82 ++ part83

end PTRS.Sweep

namespace PTRSCertificate
open PTRS.Sweep

/-- Folding the encoded brackets gives the displayed final state, including the overlap and validity flags. -/
theorem atlas_sweep : run {} stream =
    ⟨1584302968048, 0, 0, 1635, 35, 783, 1337, 1554, true, true⟩ := by sorry

end PTRSCertificate
