module

public import Std

@[expose] public section

/-! Finite certificate. Event code = 4*floor(10^9*lower endpoint bound) + tag.
Tags 0/1 open/close an envelope loss and tags 2/3 open/close a squeeze gain.
The first event is at 10, included. Each subsequent true endpoint is in the
closed bracket [tick,tick+2]/10^9. The bridge from analytic root enclosures to
these brackets is checked by scripts/events.py, outside Lean. -/
namespace PTRS.Sweep

/-- Ticks per unit rate. -/
def scale := 1000000000

/-- Active bins, openings, union totals and validity flags at the last tick. -/
structure State where
  last : Nat := 0
  loss : Nat := 0
  gain : Nat := 0
  lossStarts : Nat := 0
  gainStarts : Nat := 0
  components : Nat := 0
  integerCount : Nat := 0
  lastInteger : Nat := 0
  triple : Bool := false
  ok : Bool := true
  deriving DecidableEq, Repr

/-- Process a boundary and count integers in the preceding active span. -/
def step (z : State) (code : Nat) : State :=
  let n := code / 4
  let op := code % 4
  let l := z.loss + (if op = 0 then 1 else 0) - (if op = 1 then 1 else 0)
  let g := z.gain + (if op = 2 then 1 else 0) - (if op = 3 then 1 else 0)
  let first := z.last == 0
  let was := z.loss + z.gain > 0
  let seen := (if was then n / scale - z.last / scale else 0)
  let valid := if first then code == 40*scale else
    z.last + 2 < n && n % scale != 0 && (n + 2) / scale == n / scale
  { last := n
    loss := l
    gain := g
    lossStarts := z.lossStarts + (if op = 0 then 1 else 0)
    gainStarts := z.gainStarts + (if op = 2 then 1 else 0)
    components := z.components + (if was then 0 else 1)
    integerCount := z.integerCount + seen + (if first then 1 else 0)
    lastInteger := if first then 10 else if seen > 0 then n / scale else z.lastInteger
    triple := z.triple || (l + g == 3)
    ok := z.ok && valid && (op != 1 || z.loss != 0) && (op != 3 || z.gain != 0)
      && l ≤ 2 && g ≤ 1 }

/-- Fold the tagged boundaries from left to right. -/
def run (z : State) (xs : List Nat) := xs.foldl step z

theorem run_append (z : State) (xs ys : List Nat) :
    run z (xs ++ ys) = run (run z xs) ys := by simp [run]
end PTRS.Sweep
