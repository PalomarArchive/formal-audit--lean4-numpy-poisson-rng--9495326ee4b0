module

public import Poisson.Area

@[expose] public section

/-! Integrating the height errors in bins 16 and 35 rules out a common scale. -/
namespace PTRS
open Scalar
open scoped NNReal

/-- The shortcut increases the area at 16 and the cap decreases it at 35. -/
theorem area_signs {E : ℝ≥0} (he : ExpBox E) :
    binArea low (H 16 E) < binArea low (accept 16 E) ∧
    binArea high (accept 35 E) < binArea high (H 35 E) := by
  obtain ⟨⟨h16, a16⟩, ⟨h35, a35⟩⟩ := heights_integrable E
  exact ⟨binArea_lt measurable_low h16 a16 (fun _ => low_ok he)
      (l := quick) (r := rat 7005 100000) (by exactQ) (fun _ => low_strict he),
    binArea_lt measurable_high a35 h35 (fun _ => high_ok he)
      (l := rat 6842 100000) (r := rat 685 10000) (by exactQ) (fun _ => high_strict he)⟩

/-- The accepted areas cannot be proportional to the prescribed areas. -/
theorem no_common_scale {E : ℝ≥0} (he : ExpBox E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * binArea low (H 16 E) ∧
                 binArea high (accept 35 E) = c * binArea high (H 35 E) :=
  scale_no_match (area_signs he).1 (area_signs he).2

/-- Substitution of the ideal masses rules out a common normalization to the target. -/
theorem wrong_returned_law {E : ℝ≥0} (he : ExpBox E)
    (ideal16 : binArea low (H 16 E) = emb (factor 16) / E)
    (ideal35 : binArea high (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : ℝ≥0, binArea low (accept 16 E) = c * (emb (factor 16) / E) ∧
                 binArea high (accept 35 E) = c * (emb (factor 35) / E) := by
  rw [←ideal16, ←ideal35]
  exact no_common_scale he

variable {R : Type} [Scalar R]

/-- An obstruction independent of M, exp and integration. The two prescribed
heights cannot both be admissible for any positive vertical scaling. -/
theorem no_vertical_repair (c : R) (hc : z0 < c) :
    low (rat 7002 100000 : R) ∧ high (rat 6845 100000 : R) ∧
    ¬ (v ≤ c * W 16 (rat 7002 100000) ∧ c * W 35 (rat 6845 100000) ≤ unitH) := by
  have hbox : ExpBox (emb eLo : R) := ⟨leRefl _,weaken box_nonempty⟩
  refine ⟨(low_strict hbox (by exactQ) (by exactQ)).1,
          (high_strict hbox (by exactQ) (by exactQ)).1, ?_⟩
  have h : W 16 (rat 7002 100000 : R) < v * W 35 (rat 6845 100000) := by
    unfold W
    exactQ
  rintro ⟨h1,h2⟩
  have h3 := posMul h hc
  rw [comm _ c,assoc,comm (W 35 _) c] at h3
  have h4 := prodMono (leRefl v) h2
  rw [comm v unitH, show unitH * v = (v : R) from oneMul v] at h4
  exact notLe (ltLe h3 h4) h1
end PTRS
