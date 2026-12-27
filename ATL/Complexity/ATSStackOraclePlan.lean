import ATL.Complexity.ATSStackOracleDispatch
import ATL.Complexity.ATSStackHalt

/-! Auxiliary deterministic trace for the proof only. For each finite
prefix take the edits of the given mathematical run and forget all its
oracle data. The ordinary compiler then witnesses a sequence of column
layouts. Neither a prefix nor its length enters the physical table. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {Q K A : Type} (P : Table Q K A) (O : Word → Bool)
  (w : Word) (h : Nat)

def next (j : Fin (h+1)) : Fin (h+1) := ⟨min (j.val+1) h,by omega⟩

def plan : Program (Fin (h+1)) K A where
  start := 0
  answer _ := none
  input := P.input
  instruction j _ := (next h j,(deliver P O (run P O w j.val)).edits)

def slot (n i : Nat) := Program.elapsed n i+i

theorem slot_next (n i : Nat) : slot n (i+1) = slot n i+1+(2*(max n 1+i)+3) := by
  rw [slot,slot,Program.elapsed_succ]; omega

theorem slot_mono (n : Nat) {i j : Nat} (h : i ≤ j) :
    slot n i ≤ slot n j :=
  Nat.add_le_add (Program.elapsed_mono _ h) h

variable [Listing Q] [Listing K] [Listing A]

omit [Listing Q] in
theorem layout (i : Nat) :
    (plan P O w h).Ready w (Program.elapsed w.length i) (i : Int)
      ((plan P O w h).run w i) (max w.length 1+i) :=
  (plan P O w h).ready_before w i (fun _ _ => rfl)

theorem schedule (i : Nat) (le : i ≤ h)
    (live : ∀ j < i, observe P O w j = none) :
    ((plan P O w h).run w i).control.val = i ∧
    ((plan P O w h).run w i).stacks = (run P O w i).stacks ∧
    ATSOracleTape.run (compile P) O w (slot w.length i) =
      place ((plan P O w h).compile.run w (Program.elapsed w.length i))
        (ready (run P O w i).control) (run P O w i).buffer := by
  induction i with
  | zero =>
    rw [slot,Program.elapsed,Nat.zero_mul]
    exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨pc,same,start⟩ := ih (by omega) (fun j hj => live j (by omega))
    let R := plan P O w h
    let d := deliver P O (run P O w i)
    let j := next h (R.run w i).control
    have act : P.answer (run P O w i).control = none := live i (by omega)
    have cmd : R.instruction (R.run w i).control (tops (R.run w i).stacks) =
        (j,d.edits) := by
      change (j,(deliver P O (run P O w ((plan P O w h).run w i).control.val)).edits) = _
      rw [pc]
    have val : j.val = i+1 := by
      change min (((plan P O w h).run w i).control.val+1) h = i+1
      rw [pc,Nat.min_eq_left le]
    have state : R.run w (i+1) = ⟨j,edit d.edits (R.run w i).stacks⟩ := by
      rw [Program.run,Program.tick,show R.answer (R.run w i).control = none from rfl]
      simp only [cmd]
    have a := layout P O w h i
    have e : R.input = P.input := rfl
    have enter := (dispatched O e a act same).1
    rw [← start,← ATSOracleTape.run] at enter
    have endRun := (sweep e a rfl cmd enter).1
    rw [slot_next,Program.elapsed_succ,run,tick,act]
    unfold R at state
    rw [state,same]
    exact ⟨val,rfl,endRun⟩

end ATL.Complexity.ATSStack.Oracle
