module

public import Poisson.Bins
public import Poisson.Real

@[expose] public section

/-! Lebesgue integration in the horizontal proposal coordinate. -/
namespace PTRS
open Scalar MeasureTheory Set
open scoped NNReal

section
variable {R : Type} [Scalar R]

/-- Existence of a finite upper bound on B. -/
def BoundedOnBin (B : R → Prop) (f : R → R) : Prop :=
  ∃ C : R, ∀ s, B s → f s ≤ C

theorem accepted_bounded (B : R → Prop) (k : Nat) (E : R) :
    BoundedOnBin B (accept k E) := by
  refine ⟨unitH, fun s _ => leTrans (cut_left _ _) ?_⟩
  unfold cap
  split
  · have ht : (tail : R) < unitH := by exactQ
    exact weaken (ltTrans (by assumption) ht)
  · exact leRefl _

theorem high_lower_s {s : R} (hs : high s) : rat 67 1000 < s := by
  rcases compare s (rat 67 1000) with h | h
  · have h₁ : (emb ((q 36).minus centre) : R) < g (rat 67 1000) := by exactQ
    exact False.elim (notLe (ltTrans hs.2.2.2 h₁) (g_anti hs.1 h))
  · exact h

end

theorem measurable_g : Measurable (g : ℝ≥0 → ℝ≥0) :=
  (measurable_id'.const_sub half).mul ((measurable_id'.const_div (rat 2 * a)).const_add b)

theorem measurable_low : MeasurableSet (binSet low) := by
  simp only [binSet, low, ofPred_and]
  have hs : Measurable (fun s : ℝ => s.toNNReal) := measurable_id'.real_toNNReal
  have hg := measurable_g.comp hs
  refine measurableSet_Ici.inter ?_
  exact (measurableSet_lt measurable_const hs).inter
    ((measurableSet_le hs measurable_const).inter
      ((measurableSet_lt measurable_const hg).inter (measurableSet_le hg measurable_const)))

theorem measurable_high : MeasurableSet (binSet high) := by
  simp only [binSet, high, ofPred_and]
  have hs : Measurable (fun s : ℝ => s.toNNReal) := measurable_id'.real_toNNReal
  have hg := measurable_g.comp hs
  refine measurableSet_Ici.inter ?_
  exact (measurableSet_lt measurable_const hs).inter
    ((measurableSet_le hs measurable_const).inter
      ((measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)))

theorem measurable_H (k : Nat) (E : ℝ≥0) : Measurable (H k E) :=
  (((measurable_id'.mul measurable_id').const_div a).const_add b).const_mul (emb (factor k) / E)

theorem measurable_accept (k : Nat) (E : ℝ≥0) : Measurable (accept k E) := by
  have hc : Measurable (cap : ℝ≥0 → ℝ≥0) := by
    unfold cap
    exact Measurable.ite (measurableSet_lt measurable_id' measurable_const)
      measurable_id' measurable_const
  have hl : Measurable (shortcut : ℝ≥0 → ℝ≥0) := by
    unfold shortcut
    exact Measurable.ite (measurableSet_le measurable_const measurable_id')
      measurable_const measurable_const
  have hh := measurable_H k E
  have hr : Measurable (fun s => raiseTo (shortcut s) (H k E s)) := by
    unfold raiseTo
    exact Measurable.ite (measurableSet_lt hh hl) hl hh
  unfold accept cut
  exact Measurable.ite (measurableSet_lt hc hr) hc hr

theorem integrable_height {B : ℝ≥0 → Prop} (hm : MeasurableSet (binSet B))
    (hs : ∀ s, B s → s ≤ half)
    {f : ℝ≥0 → ℝ≥0} (hf : Measurable f) (hb : BoundedOnBin B f) :
    IntegrableOn (height f) (binSet B) := by
  have hsub : binSet B ⊆ Icc (0 : ℝ) (half : ℝ≥0) :=
    fun s h => ⟨h.1, Real.toNNReal_le_iff_le_coe.mp (hs s.toNNReal h.2)⟩
  have hmeas : Measurable (height f) :=
    (hf.comp measurable_id'.real_toNNReal).coe_nnreal_real
  obtain ⟨c, hc⟩ := hb
  refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono hsub) measure_Icc_lt_top)
    hmeas.aestronglyMeasurable c (ae_restrict_of_forall_mem hm ?_)
  intro s h
  rw [height, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.mpr (hc s.toNNReal h.2)

/-- Both heights are integrable on a measurable bin separated from the pole at zero. -/
theorem integrable_heights_on {B : ℝ≥0 → Prop} (hm : MeasurableSet (binSet B))
    {l : ℝ≥0} (hl : z0 < l) (hs : ∀ s, B s → l < s ∧ s ≤ half) (k : Nat) (E : ℝ≥0) :
    IntegrableOn (height (H k E)) (binSet B) ∧
    IntegrableOn (height (accept k E)) (binSet B) := by
  have hbin : ∀ s, B s → s ≤ half := fun s h => (hs s h).2
  have hb : BoundedOnBin B (H k E) :=
    ⟨H k E l, fun s h => prodMono (leRefl _) (jac_anti hl (hs s h).1.le)⟩
  exact ⟨integrable_height hm hbin (measurable_H k E) hb,
    integrable_height hm hbin (measurable_accept k E) (accepted_bounded B k E)⟩

/-- The prescribed and implemented heights are Lebesgue integrable in their bins. -/
theorem heights_integrable (E : ℝ≥0) :
    (IntegrableOn (height (H 16 E)) (binSet low) ∧
     IntegrableOn (height (accept 16 E)) (binSet low)) ∧
    (IntegrableOn (height (H 35 E)) (binSet high) ∧
     IntegrableOn (height (accept 35 E)) (binSet high)) :=
  ⟨integrable_heights_on measurable_low (l := rat 55 1000) (by exactQ)
      (fun _ h => ⟨low_s h, h.2.1⟩) 16 E,
    integrable_heights_on measurable_high (l := rat 67 1000) (by exactQ)
      (fun _ h => ⟨high_lower_s h, h.2.1⟩) 35 E⟩

/-- The positive difference on the open interval has support of positive measure. -/
theorem binArea_lt {B : ℝ≥0 → Prop} (hm : MeasurableSet (binSet B))
    {f g : ℝ≥0 → ℝ≥0} (hf : IntegrableOn (height f) (binSet B))
    (hg : IntegrableOn (height g) (binSet B)) (hle : ∀ s, B s → f s ≤ g s)
    {l r : ℝ≥0} (hlr : l < r) (hlt : ∀ s, l < s → s < r → B s ∧ f s < g s) :
    binArea B f < binArea B g := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (binSet B)] (height g - height f) := by
    refine ae_restrict_of_forall_mem hm fun s hs => ?_
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hle s.toNNReal hs.2))
  have hsub : Ioo (l : ℝ) (r : ℝ) ⊆ Function.support (height g - height f) ∩ binSet B := by
    intro s hs
    have hs0 := le_trans l.coe_nonneg hs.1.le
    obtain ⟨hb, h⟩ := hlt s.toNNReal (Real.lt_toNNReal_iff_coe_lt.mpr hs.1)
      ((Real.toNNReal_lt_iff_lt_coe hs0).mpr hs.2)
    exact ⟨(sub_pos.mpr (NNReal.coe_lt_coe.mpr h)).ne', hs0, hb⟩
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hg.sub hf)).mpr
    (lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr (NNReal.coe_lt_coe.mpr hlr))
      (measure_mono hsub))
  simp only [Pi.sub_apply, integral_sub hg.integrable hf.integrable, sub_pos] at hpos
  exact hpos

end PTRS
