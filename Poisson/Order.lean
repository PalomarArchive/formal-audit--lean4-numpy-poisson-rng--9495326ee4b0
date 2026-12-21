module

public import Poisson.Defs

@[expose] public section

namespace PTRS
open Scalar
variable {R : Type} [Scalar R]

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
