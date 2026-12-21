import Poisson.Constants

/-! The actual two half-open candidate bins, including the signs of u.
For output 16, u<0 and 16 ≤ centre - g(s) < 17.
For output 35, u>0 and 35 ≤ centre + g(s) < 36. -/
namespace PTRS
open Scalar
noncomputable section
open Classical
variable {R : Type} [Scalar R]

def low (s : R) : Prop :=
  z0 < s ∧ s ≤ half ∧ emb (centre.minus (q 17)) < g s ∧ g s ≤ emb (centre.minus (q 16))

def high (s : R) : Prop :=
  z0 < s ∧ s ≤ half ∧ emb ((q 35).minus centre) ≤ g s ∧ g s < emb ((q 36).minus centre)

def shortcut (s : R) := if quick ≤ s then (v : R) else z0
def cap (s : R) := if s < tail then s else unitH
def raiseTo (l h : R) := if h < l then l else h
def cut (c h : R) := if c < h then c else h
def accept (k : Nat) (E s : R) := cut (cap s) (raiseTo (shortcut s) (H k E s))

theorem raise_left (l h : R) : l ≤ raiseTo l h := by
  unfold raiseTo
  split
  · exact leRefl _
  · exact not_lt_le (by assumption)

theorem raise_right (l h : R) : h ≤ raiseTo l h := by
  unfold raiseTo
  split
  · exact weaken (by assumption)
  · exact leRefl _

theorem cut_left (c h : R) : cut c h ≤ c := by
  unfold cut
  split
  · exact leRefl _
  · exact not_lt_le (by assumption)

theorem cut_right (c h : R) : cut c h ≤ h := by
  unfold cut
  split
  · exact weaken (by assumption)
  · exact leRefl _

theorem low_s {s : R} (hs : low s) : rat 55 1000 < s := by
  rcases compare s (rat 55 1000) with h|h
  · have h₁ : (emb (centre.minus (q 16)) : R) < g (rat 55 1000) := by exactQ
    exact False.elim (notLe h₁ (leTrans (g_anti hs.1 h) hs.2.2.2))
  · exact h

theorem high_s {s : R} (hs : high s) : s < rat 85 1000 := by
  rcases compare (rat 85 1000) s with h|h
  · have h₁ : g (rat 85 1000 : R) < emb ((q 35).minus centre) := by exactQ
    have hp : (z0 : R) < rat 85 1000 := by exactQ
    exact False.elim (notLe h₁ (leTrans hs.2.2.1 (g_anti hp h)))
  · exact h

theorem low_ok {E s : R} (he : ExpBox E) (hs : low s) :
    H 16 E s ≤ accept 16 E s := by
  have ht : (tail : R) < rat 55 1000 := by exactQ
  have hcap : cap s = unitH := by
    have hnt : ¬s < tail := fun h => notLe h (weaken (ltTrans ht (low_s hs)))
    exact if_neg hnt
  have hp : (z0 : R) < rat 55 1000 := by exactQ
  have hhi := leLt (H_anti exp_lower_pos he.1 hp (weaken (low_s hs))) low_no_cap
  unfold accept cut
  rw [hcap]
  split
  · exact weaken hhi
  · exact raise_right _ _

theorem high_ok {E s : R} (he : ExpBox E) (hs : high s) :
    accept 35 E s ≤ H 35 E s := by
  have hlt := ltLe high_no_quick (H_anti (exp_pos he) he.2 hs.1 (weaken (high_s hs)))
  have hsh : shortcut s ≤ H 35 E s := by
    unfold shortcut
    split
    · exact weaken hlt
    · exact zeroLe _
  unfold accept raiseTo
  rw [if_neg (fun h => notLe h hsh)]
  exact cut_right _ _

/-- An entire open interval witnesses overacceptance. -/
theorem low_strict {E s : R} (he : ExpBox E) (l : quick < s) (r : s < rat 7005 100000) :
    low s ∧ H 16 E s < accept 16 E s := by
  have hp : (z0 : R) < quick := by exactQ
  have h₁ : (emb (centre.minus (q 17)) : R) < g (rat 7005 100000) := by exactQ
  have h₂ : g (quick : R) < emb (centre.minus (q 16)) := by exactQ
  have hs : low s :=
    ⟨ltTrans hp l, weaken (ltTrans r (by exactQ)),
     ltLe h₁ (g_anti (ltTrans hp l) (weaken r)),
     leTrans (g_anti hp (weaken l)) (weaken h₂)⟩
  have hlt := leLt (H_anti exp_lower_pos he.1 hp (weaken l)) low_quick
  have ht : (tail : R) < quick := by exactQ
  have hc : cap s = unitH := if_neg (fun h => notLe h (weaken (ltTrans ht l)))
  have hv : shortcut s = v := if_pos (weaken l)
  have hv1 : (v : R) < unitH := by exactQ
  refine ⟨hs, ?_⟩
  unfold accept
  rw [hc,hv]
  unfold cut
  split
  · exact ltTrans hlt hv1
  · exact ltLe hlt (raise_left _ _)

/-- An entire open interval witnesses a clipped envelope. -/
theorem high_strict {E s : R} (he : ExpBox E) (l : rat 6842 100000 < s)
    (r : s < rat 685 10000) : high s ∧ accept 35 E s < H 35 E s := by
  have hp : (z0 : R) < rat 6842 100000 := by exactQ
  have h₁ : (emb ((q 35).minus centre) : R) < g (rat 685 10000) := by exactQ
  have h₂ : g (rat 6842 100000 : R) < emb ((q 36).minus centre) := by exactQ
  have hs : high s :=
    ⟨ltTrans hp l, weaken (ltTrans r (by exactQ)),
     weaken (ltLe h₁ (g_anti (ltTrans hp l) (weaken r))),
     leLt (g_anti hp (weaken l)) h₂⟩
  have ht : (tail : R) < rat 6842 100000 := by exactQ
  have hc : cap s = unitH := if_neg (fun h => notLe h (weaken (ltTrans ht l)))
  have hlt := ltLe high_cap (H_anti (exp_pos he) he.2 hs.1 (weaken r))
  refine ⟨hs, ?_⟩
  unfold accept
  rw [hc]
  exact leLt (cut_left _ _) hlt
end
end PTRS
