import Poisson.Constants

/-! Closed arithmetic checks for the integer mean 26. Use the indicated
lower/upper root bounds in every expression. All fractions are nonnegative.
The real-arithmetic interpretation of these inequalities is in Section 2. -/
namespace PTRS.At26
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def lo := q 509901 100000
def hi := q 509902 100000
def l := q 701 10000
def r := q 683 10000
def centre26 := q 2643 100
def b (x : Q) := (q 931 1000).plus ((q 253 100).times x)
def a (x : Q) := ((q 2483 100000).times (b x)).minus (q 59 1000)
def v (x : Q) := (q 9277 10000).minus ((q 36224 10000).ratio ((b x).minus (q 2)))
def M (x : Q) := (q 11239 10000).plus ((q 11328 10000).ratio ((b x).minus (q 34 10)))
def g (x s : Q) :=
  ((q 1 2).minus s).times ((b x).plus (((q 2).times (a x)).ratio s))
def weight (k : Nat) := q (26^k) (fac k)
def W (x s : Q) (k : Nat) :=
  (weight k).times ((b x).plus ((a x).ratio (s.times s)))
def num : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*num n + 26^(n+1)
def e0 := q (num 64) (fac 64)
def e1 := e0.plus (weight 64)
def loScale := (v lo).ratio (W hi l 16)
def hiScale := (q 1).ratio (W lo r 35)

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
