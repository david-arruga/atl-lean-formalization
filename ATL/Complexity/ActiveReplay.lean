import ATL.Complexity.ActiveSchedule

/-! Equality of individual transitions, including halted and malformed states. -/
namespace ATL.Complexity.ActiveReplay
open SharedTable ActiveSchedule
open LabelSchedule (State)
variable {k q p : Nat} (d : Dense k q p) (c : MenuCache.Cache)
  (labels : IndexMemory.Bank) (b : PrefixImage.Image) (u : IndexKernel.Input)
local notation "X" => Input.mk (k := k) (p := p) (Dense.targets d) c labels b u

theorem dispatchEq (z : RegionProgram.State) (op data : Nat) :
    dispatch X z op data =
      if op = 0 then State.atom z data (LabelCode.start z labels)
      else State.base (FetchControl.dispatch d c.volume u b z op data) := by
  match op with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem step (r : State k q) :
    tick X r = LabelSchedule.tick d c.rows c.volume u b labels r := by
  cases r with
  | atom => rfl
  | base s =>
    cases s with
    | read z v =>
      obtain ⟨pc,f,w⟩ := v
      cases pc <;> first | rfl | exact dispatchEq d c labels b u z f.src f.dst
    | writing z a mode v => cases v <;> rfl
    | _ => rfl

end ATL.Complexity.ActiveReplay
