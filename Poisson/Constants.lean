import Poisson.Order

/-! Exact arithmetic at lambda = 2601/100. The square root is 51/10.
All constants below are fractions of natural numbers. -/
namespace PTRS
open Scalar
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def lambdaQ := q 2601 100
def rootQ := q 51 10

theorem root_correct :
    let x := Q.times rootQ rootQ
    x.n * lambdaQ.d = lambdaQ.n * x.d := by decide

def bQ := (q 931 1000).plus ((q 253 100).times rootQ)
def aQ := ((q 2483 100000).times bQ).minus (q 59 1000)
def invAlpha := (q 11239 10000).plus
    ((q 11328 10000).ratio (bQ.minus (q 34 10)))
def vQ := (q 9277 10000).minus ((q 36224 10000).ratio (bQ.minus (q 2)))
def centre := lambdaQ.plus (q 43 100)
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

/-- lambda^k / k! -/
def weight (k : Nat) := q (2601^k) (100^k * fac k)

/-- Numerator of the sum through term n over denominator 100^n * n!. -/
def seriesNum : Nat → Nat
  | 0 => 1
  | n+1 => 100*(n+1)*seriesNum n + 2601^(n+1)

def series (n : Nat) := q (seriesNum n) (100^n * fac n)
def eLo := series 64
def eHi := eLo.plus (weight 64)

variable {R : Type} [Scalar R]
/-- An enclosure, not an oracle for the desired result. The tail after term 64
is smaller than term 64 because all further ratios are < 1/2. -/
def ExpBox (E : R) := emb eLo ≤ E ∧ E ≤ emb eHi

def a : R := emb aQ
def b : R := emb bQ
def v : R := emb vQ
def half : R := rat 1 2
def quick : R := rat 7 100
def tail : R := rat 13 1000
def z0 : R := rat 0
def unitH : R := rat 1
def g (s : R) := (half - s) * (b + (rat 2 * a) / s)
def jac (s : R) := b + a / (s*s)
def factor (k : Nat) := (weight k).ratio invAlpha
def H (k : Nat) (E s : R) := (emb (factor k) / E) * jac s

/-- Fold exact constants in the scalar model, then reduce in the Lean kernel. -/
macro "exactQ" : tactic => `(tactic| (
    simp only [H, g, jac, half, rat, z0, unitH, quick, tail, a, b, v,
      Scalar.plusQ, Scalar.timesQ, Scalar.minusQ, Scalar.ratioQ, Scalar.ltQ]
    unfold Q.below
    decide +kernel))

theorem exp_lower_pos : (z0 : R) < emb eLo := by exactQ
theorem box_nonempty : (emb eLo : R) < emb eHi := by exactQ
theorem exp_pos {E : R} (h : ExpBox E) : z0 < E :=
  ltLe exp_lower_pos h.1

theorem prod_pos {x y : R} (hx : z0 < x) (hy : z0 < y) : z0 < x*y := by
  have h := posMul hx hy
  rw [z0,rat,zeroMul] at h
  exact h

theorem g_anti {s r : R} (hs : z0 < s) (h : s ≤ r) : g r ≤ g s :=
  prodMono (subAnti half h) (addMono b (divAnti _ hs h))

theorem jac_anti {s r : R} (hs : z0 < s) (h : s ≤ r) : jac r ≤ jac s :=
  addMono b (divAnti a (prod_pos hs hs) (prodMono h h))

theorem H_anti {s r e f : R} {k : Nat} (he : z0 < e) (hef : e ≤ f)
    (hs : z0 < s) (h : s ≤ r) : H k f r ≤ H k e s :=
  prodMono (divAnti _ he hef) (jac_anti hs h)

theorem low_no_cap : H 16 (emb eLo : R) (rat 55 1000) < unitH := by exactQ
theorem low_quick : H 16 (emb eLo : R) quick < v := by exactQ
theorem high_no_quick : v < H 35 (emb eHi : R) (rat 85 1000) := by exactQ
theorem high_cap : unitH < H 35 (emb eHi : R) (rat 685 10000) := by exactQ
end PTRS
