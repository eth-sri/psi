namespace QSym.PSIProof
open PSI Restart Distribution
noncomputable section

abbrev Row := ℕ × Fields 1 (ℕ → Option ℝ)
def pack (xs : List ℝ) : Row := (xs.length, fun _ i => xs[i]?)

-- The state common to all visits is the counter. The flag is local to a visit.
def one {α : Type} (cap stride : ℕ) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1)
    (x : ℕ) (exit : Bool → ℕ → Program α) : Program α :=
  whileTest (fun z : Bool × ℕ => some (z.1 && decide (z.2 < cap)))
    (fun z next => sample (flip q hq) fun b =>
       assign (some (z.2 + stride)) fun y => next (b,y))
    (true,x) (fun z => exit z.1 z.2)

-- Replay from the initial state to the queried visit, before taking a mean.
def atVisit (cap stride : ℕ) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1)
    (reward : Bool → Program ℝ) (j x : ℕ) : Program ℝ :=
  repeatLoop j (fun y next => one cap stride q hq y fun _ z => next z)
    x (fun y => one cap stride q hq y fun b _ => reward b)

def appendReadings (cap stride : ℕ) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1)
    (reward : Bool → Program ℝ) (x times : ℕ) (init : ℕ × ℕ × List ℝ) : Program Row :=
  repeatLoop times (fun st next =>
    one cap stride q hq st.2.1 fun _ y =>
      assign (PSI.mean (atVisit cap stride q hq reward st.1 x)) fun r =>
        next (st.1+1, y, st.2.2 ++ [r])) init (fun st => ret (some (pack st.2.2)))

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem readings (cap stride : ℕ) (hs : 0 < stride) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1)
    (reward : Bool → Program ℝ) (lo hi : ℚ)
    (hf : Moment (reward false).run lo) (ht : Moment (reward true).run hi)
    (x times : ℕ) :
    At (appendReadings cap stride q hq reward x times (0,x,[])).run
      (pack ((answers lo hi q (left cap stride x) times).map Rat.cast)) :=
  loops (f := fun b => (reward b).run) (lo := lo) (hi := hi)
    (counter_ranked cap stride hs q hq) hf ht
    (fun j y => (atVisit cap stride q hq reward j y).run)
    (fun _ => rfl) (fun _ _ => rfl) pack x
    (fun n st => (appendReadings cap stride q hq reward x n st).run)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) times
