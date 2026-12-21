import Poisson.Law

namespace PTRS
open Scalar
set_option maxHeartbeats 1000000

/-- No quantification over an abstract scalar here. Fraction comparisons
are inequalities on natural numbers. These are the two bin checks and the
strict ordering of the two incompatible scale constraints. -/
def displacementQ (s : Q) : Q :=
  ((q 1 2).minus s).times (bQ.plus (((q 2).times aQ).ratio s))
def slopeQ (s : Q) : Q := bQ.plus (aQ.ratio (s.times s))

theorem obstruction_arithmetic :
    let l := q 7002 100000
    let r := q 6845 100000
    Q.below (q 7 100) l ∧ Q.below (q 13 1000) r ∧
    Q.below (centre.minus (q 17)) (displacementQ l) ∧
    Q.below (displacementQ l) (centre.minus (q 16)) ∧
    Q.below ((q 35).minus centre) (displacementQ r) ∧
    Q.below (displacementQ r) ((q 36).minus centre) ∧
    Q.below ((weight 16).times (slopeQ l))
      (vQ.times ((weight 35).times (slopeQ r))) := by
  dsimp only
  unfold Q.below
  decide +kernel

/-- Interpolating between centers less than one unit apart gives no new
candidate. The scaled integers can be in any common denominator. -/
theorem floor_between {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d) :
    (x+b)/d = (x+a)/d ∨ (x+b)/d = (x+c)/d := by
  have hd : 0 < d := by omega
  have mono : ∀ {u v : Nat}, u ≤ v → u/d ≤ v/d := fun {u v} h =>
    (Nat.le_div_iff_mul_le hd).2 (Nat.le_trans (Nat.div_mul_le_self u d) h)
  have p := mono (Nat.add_le_add_left hab x)
  have q' := mono (Nat.add_le_add_left hbc x)
  have g : x+c ≤ (x+a)+d := by omega
  have h := mono g
  rw [Nat.add_div_right _ hd] at h
  omega

noncomputable section
open Classical
variable {R : Type} [Scalar R]

def clip (l u h : R) := cut u (raiseTo l h)

theorem no_clip {l u h : R} (a : l ≤ h) (b : h ≤ u) : clip l u h = h := by
  unfold clip cut raiseTo
  rw [if_neg (fun e => notLe e a), if_neg (fun e => notLe e b)]

theorem no_loss {l u h good : R} (a : h ≤ good) (b : good ≤ u) :
    h ≤ clip l u h := by
  unfold clip cut
  split
  · exact leTrans a b
  · exact raise_right _ _

theorem no_gain {l u h good : R} (a : good ≤ h) (b : l ≤ good) :
    clip l u h ≤ h := by
  unfold clip raiseTo
  rw [if_neg (fun e => notLe e (leTrans b a))]
  exact cut_right _ _

theorem interpolated_height {l u : R} {x a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hspan : c < a+d)
    (H' : Nat → R)
    (left : l ≤ H' ((x+a)/d) ∧ H' ((x+a)/d) ≤ u)
    (right : l ≤ H' ((x+c)/d) ∧ H' ((x+c)/d) ≤ u) :
    clip l u (H' ((x+b)/d)) = H' ((x+b)/d) := by
  rcases floor_between (x:=x) hab hbc hspan with e|e
  · rw [e]
    exact no_clip left.1 left.2
  · rw [e]
    exact no_clip right.1 right.2
end
end PTRS
