module

public import Poisson.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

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
