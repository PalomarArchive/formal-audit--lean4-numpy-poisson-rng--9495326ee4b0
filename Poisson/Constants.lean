module

public import Poisson.Order

@[expose] public section

/-! Exact arithmetic at lambda = 2601/100. The square root is 51/10.
All constants below are fractions of natural numbers. -/
namespace PTRS
open Scalar
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem root_correct :
    let x := Q.times rootQ rootQ
    x.n * lambdaQ.d = lambdaQ.n * x.d := by decide

variable {R : Type} [Scalar R]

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
