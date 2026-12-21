import Poisson.Bins

/-! Order interface for areas. We use only strict comparison on a subinterval.
The real-area argument and the change of variable are given in the
paper. No equality about either of the two *computed* masses is a premise. -/
namespace PTRS
open Scalar
variable {R : Type} [Scalar R]

/-- The comparison rule needed of integration on a bounded bin. For the ordinary
lower integral this follows by adding a uniform positive step function
on the witness interval. We restrict to functions bounded on the bin. -/
def BoundedOnBin (B : R → Prop) (f : R → R) : Prop :=
  ∃ C : R, ∀ s, B s → f s ≤ C

def StrictArea (B : R → Prop) (A : (R → R) → R) : Prop :=
  ∀ f g : R → R, BoundedOnBin B f → BoundedOnBin B g →
    (∀ s, B s → f s ≤ g s) →
    (∃ l r u v : R, l < r ∧ u < v ∧
      ∀ s, l < s → s < r → B s ∧ f s ≤ u ∧ v ≤ g s) → A f < A g

theorem accepted_bounded (B : R → Prop) (k : Nat) (E : R) :
    BoundedOnBin B (accept k E) := by
  refine ⟨unitH,fun s _ => leTrans (cut_left _ _) ?_⟩
  unfold cap
  split
  · have ht : (tail : R) < unitH := by exactQ
    exact weaken (ltTrans (by assumption) ht)
  · exact leRefl _

theorem high_lower_s {s : R} (hs : high s) : rat 67 1000 < s := by
  rcases compare s (rat 67 1000) with h|h
  · have h₁ : (emb ((q 36).minus centre) : R) < g (rat 67 1000) := by exactQ
    exact False.elim (notLe (ltTrans hs.2.2.2 h₁) (g_anti hs.1 h))
  · exact h

theorem area_signs {E : R} (he : ExpBox E) {A B : (R → R) → R}
    (ha : StrictArea low A) (hb : StrictArea high B) :
    A (H 16 E) < A (accept 16 E) ∧ B (accept 35 E) < B (H 35 E) := by
  constructor
  · have hp : (z0 : R) < rat 55 1000 := by exactQ
    have hw : (quick : R) < rat 7005 100000 := by exactQ
    apply ha _ _ _ (accepted_bounded _ _ _) (fun _ => low_ok he)
    · refine ⟨quick,rat 7005 100000,H 16 (emb eLo) quick,v,hw,low_quick, ?_⟩
      intro s l r
      have hq : (z0 : R) < quick := by exactQ
      refine ⟨(low_strict he l r).1, H_anti exp_lower_pos he.1 hq (weaken l), ?_⟩
      have ht : (tail : R) < quick := by exactQ
      have hc : cap s = unitH := if_neg (fun h => notLe h (weaken (ltTrans ht l)))
      have hv : shortcut s = v := if_pos (weaken l)
      unfold accept
      rw [hc,hv]
      unfold cut
      split
      · exact weaken (by exactQ)
      · exact raise_left _ _
    · exact ⟨H 16 E (rat 55 1000),fun _ hs =>
        H_anti (exp_pos he) (leRefl E) hp (weaken (low_s hs))⟩
  · have hp : (z0 : R) < rat 67 1000 := by exactQ
    have hw : (rat 6842 100000 : R) < rat 685 10000 := by exactQ
    apply hb _ _ (accepted_bounded _ _ _) _ (fun _ => high_ok he)
    · refine ⟨rat 6842 100000,rat 685 10000,unitH,H 35 (emb eHi) (rat 685 10000),
        hw,high_cap, ?_⟩
      intro s l r
      have hs := (high_strict he l r).1
      have ht : (tail : R) < rat 6842 100000 := by exactQ
      have hc : cap s = unitH := if_neg (fun h => notLe h (weaken (ltTrans ht l)))
      refine ⟨hs, ?_, H_anti (exp_pos he) he.2 hs.1 (weaken r)⟩
      unfold accept
      rw [hc]
      exact cut_left _ _
    · exact ⟨H 35 E (rat 67 1000),fun _ hs =>
        H_anti (exp_pos he) (leRefl E) hp (weaken (high_lower_s hs))⟩

/-- No retry normalization can match both ideal one-trial masses. -/
theorem no_common_scale {E : R} (he : ExpBox E) {A B : (R → R) → R}
    (ha : StrictArea low A) (hb : StrictArea high B) :
    ¬ ∃ c : R, A (accept 16 E) = c * A (H 16 E) ∧ B (accept 35 E) = c * B (H 35 E) :=
  scale_no_match (area_signs he ha hb).1 (area_signs he ha hb).2

/-- After substitution on unit bins, ideal areas equal p_k / M. Any common
normalization of the two returned areas still differs from this target. -/
theorem wrong_returned_law {E : R} (he : ExpBox E) {A B : (R → R) → R}
    (ha : StrictArea low A) (hb : StrictArea high B)
    (ideal16 : A (H 16 E) = emb (factor 16) / E)
    (ideal35 : B (H 35 E) = emb (factor 35) / E) :
    ¬ ∃ c : R, A (accept 16 E) = c * (emb (factor 16) / E) ∧
               B (accept 35 E) = c * (emb (factor 35) / E) := by
  rw [←ideal16, ←ideal35]
  exact no_common_scale he ha hb

def W (k : Nat) (s : R) := emb (weight k) * jac s

/-- An obstruction independent of M, exp and integration. The two prescribed
heights cannot both be admissible for ANY positive vertical scaling. -/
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
