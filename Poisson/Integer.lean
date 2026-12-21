module

public import Poisson.Constants

@[expose] public section

/-! Closed arithmetic checks for the integer mean 26. Use the indicated
lower/upper root bounds in every expression. All fractions are nonnegative.
The real-arithmetic interpretation of these inequalities is in Section 2. -/
namespace PTRS.At26
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Bin membership, violations for the published multiplier using
the Taylor bracket, and the incompatible scale bounds. -/
theorem integer_witness :
    Q.below (lo.times lo) (q 26) ∧ Q.below (q 26) (hi.times hi) ∧
    Q.below (q 7 100) l ∧ Q.below (q 13 1000) r ∧
    Q.below (q 16) (centre26.minus (g hi l)) ∧
    Q.below (centre26.minus (g lo l)) (q 17) ∧
    Q.below (q 35) (centre26.plus (g lo r)) ∧
    Q.below (centre26.plus (g hi r)) (q 36) ∧
    Q.below ((W hi l 16).ratio ((M hi).times e0)) (q 62 100) ∧
    Q.below (q 62 100) (v lo) ∧
    Q.below (q 1003 1000) ((W lo r 35).ratio ((M lo).times e1)) ∧
    Q.below hiScale loScale := by
  unfold Q.below
  decide +kernel

private theorem inconsistent (u v : Q) (h : Q.below v u) (p d : Nat) (hd : 0 < d)
    (a : u.n*d ≤ p*u.d) (b : p*v.d ≤ v.n*d) : False := by
  have t := Nat.le_trans (Nat.mul_le_mul_right v.d a)
    (show p*u.d*v.d ≤ v.n*d*u.d by
       rw [Nat.mul_right_comm p u.d v.d]
       exact Nat.mul_le_mul_right _ b)
  rw [Nat.mul_right_comm u.n d v.d,Nat.mul_right_comm v.n d u.d] at t
  exact Nat.not_lt_of_ge t (Nat.mul_lt_mul_of_pos_right h hd)

/-- No rational scale p/d, regardless of precision, meets even the
relaxed bounds forced by the two bins. -/
theorem no_rational_scale (p d : Nat) (hd : 0 < d) :
    ¬ (loScale.n*d ≤ p*loScale.d ∧ p*hiScale.d ≤ hiScale.n*d) := by
  have bad : Q.below hiScale loScale := by unfold Q.below; decide +kernel
  exact fun h => inconsistent _ _ bad p d hd h.1 h.2

end PTRS.At26
