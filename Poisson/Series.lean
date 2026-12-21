import Poisson.Law

/-! A natural-number proof for every truncation of the exponential series.
The analytic input is the specification of E as a supremum of partial sums. -/
namespace PTRS
open Scalar
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def denom (n : Nat) : Nat := 100^n * fac n

theorem denom_pos (n : Nat) : 0 < denom n := by
  unfold denom
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

theorem denom_step (n : Nat) : denom (n+1) = 100*(n+1)*denom n := by
  unfold denom
  rw [Nat.pow_succ,fac]
  ac_rfl

theorem decrease_step {n : Nat} (h : 64 ≤ n) :
    seriesNum (n+1)+2601^(n+1) ≤ 100*(n+1)*(seriesNum n+2601^n) := by
  rw [seriesNum, Nat.add_assoc, Nat.mul_add (100*(n+1))]
  apply Nat.add_le_add_left
  rw [Nat.pow_succ, ←Nat.mul_add, Nat.mul_comm (100*(n+1))]
  exact Nat.mul_le_mul_left _ (by omega)

theorem all_upper (n : Nat) (h : 64 ≤ n) :
    (seriesNum n + 2601^n) * denom 64 ≤ (seriesNum 64 + 2601^64) * denom n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n h ih =>
    apply Nat.le_trans (Nat.mul_le_mul_right (denom 64) (decrease_step h))
    rw [Nat.mul_assoc,denom_step n,Nat.mul_left_comm (seriesNum 64 + 2601^64)]
    exact Nat.mul_le_mul_left _ ih

theorem frac_den (a d : Nat) (h : 0 < d) : (q a d).d = d := by
  unfold q Q.d
  simp [Nat.sub_add_cancel h]

theorem series_den (n : Nat) : (series n).d = denom n :=
  frac_den _ _ (denom_pos n)

/-- Arithmetic certificate on all partial sums, including the extra term. -/
theorem series_le_hi (n : Nat) (h : 64 ≤ n) : ¬ Q.below eHi (series n) := by
  have u : seriesNum n * denom 64 ≤ (seriesNum 64 + 2601^64) * denom n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (all_upper n h)
  have w : (weight 64).d = denom 64 := frac_den _ _ (denom_pos _)
  unfold Q.below eHi eLo Q.plus
  rw [series_den,series_den,w,frac_den _ _ (Nat.mul_pos (denom_pos _) (denom_pos _))]
  apply Nat.not_lt.mpr
  change seriesNum n * _ ≤ (seriesNum 64 * _ + 2601^64 * _) * _
  rw [← Nat.add_mul, ← Nat.mul_assoc, Nat.mul_right_comm (seriesNum 64 + 2601^64)]
  exact Nat.mul_le_mul_right _ u

variable {R : Type} [Scalar R]
/-- E is the least upper bound of the partial sums from order 64 onwards. -/
def ExpSeries (E : R) : Prop :=
  (∀ n, 64 ≤ n → emb (series n) ≤ E) ∧
  (∀ u : R, (∀ n, 64 ≤ n → emb (series n) ≤ u) → E ≤ u)

theorem exp_box_of_series {E : R} (e : ExpSeries E) : ExpBox E := by
  refine ⟨e.1 64 (Nat.le_refl _),e.2 _ ?_⟩
  intro n h
  exact not_lt_le (fun z => series_le_hi n h ((ltQ _ _).mp z))

theorem wrong_law_of_series {E : R} (e : ExpSeries E) {A B : (R → R) → R}
    (ha : StrictArea low A) (hb : StrictArea high B)
    (ideal16 : A (H 16 E) = emb (factor 16) / E)
    (ideal35 : B (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : R, A (accept 16 E) = c * (emb (factor 16) / E) ∧
               B (accept 35 E) = c * (emb (factor 35) / E) :=
  wrong_returned_law (exp_box_of_series e) ha hb ideal16 ideal35
end PTRS
