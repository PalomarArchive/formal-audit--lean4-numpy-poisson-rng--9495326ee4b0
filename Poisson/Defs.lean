module

public import Std

@[expose] public section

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

/-- Existence of a finite upper bound on B. -/
def BoundedOnBin (B : R → Prop) (f : R → R) : Prop :=
  ∃ C : R, ∀ s, B s → f s ≤ C

/-- A uniform gap on an open subinterval makes area comparison strict. -/
def StrictArea (B : R → Prop) (A : (R → R) → R) : Prop :=
  ∀ f g : R → R, BoundedOnBin B f → BoundedOnBin B g →
    (∀ s, B s → f s ≤ g s) →
    (∃ l r u v : R, l < r ∧ u < v ∧
      ∀ s, l < s → s < r → B s ∧ f s ≤ u ∧ v ≤ g s) → A f < A g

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
