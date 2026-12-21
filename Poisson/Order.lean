import Std

/-!
A small interface for nonnegative scalars. Only order, elementary monotonicity
and evaluation on nonnegative fractions are needed. Subtraction is truncated.
No completeness, transcendental functions or decision procedure for reals.
-/
namespace PTRS

structure Q where
  n : Nat
  predDen : Nat

def Q.d (a : Q) := a.predDen + 1
def q (n : Nat) (d : Nat := 1) : Q := ⟨n, d - 1⟩
def Q.plus (x y : Q) := q (x.n*y.d + y.n*x.d) (x.d*y.d)
def Q.minus (x y : Q) := q (x.n*y.d - y.n*x.d) (x.d*y.d)
def Q.times (x y : Q) := q (x.n*y.n) (x.d*y.d)
def Q.ratio (x y : Q) := if y.n = 0 then q 0 else q (x.n*y.d) (x.d*y.n)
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

def rat (n : Nat) (d : Nat := 1) : R := emb (q n d)
theorem ltTrans {x y z : R} (h : x < y) (g : y < z) : x < z :=
  ltLe h (weaken g)

theorem not_lt_le {x y : R} (h : ¬ x < y) : y ≤ x :=
  (compare y x).resolve_right h

theorem one_pos : (rat 0 : R) < rat 1 :=
  (ltQ _ _).2 (by unfold Q.below; decide)

theorem scale_no_match {i j a b : R} (ha : i < a) (hb : b < j) :
    ¬ ∃ c : R, a = c*i ∧ b = c*j := by
  rintro ⟨c,rfl,rfl⟩
  rcases compare c (rat 1) with h|h
  · have g := prodMono h (leRefl i)
    rw [show rat 1 * i = i from oneMul i] at g
    exact notLe ha g
  · have g := prodMono (weaken h) (leRefl j)
    rw [show rat 1 * j = j from oneMul j] at g
    exact notLe hb g
end PTRS
