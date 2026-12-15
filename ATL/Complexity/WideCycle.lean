import ATL.Complexity.WideLayout

/-! The unbounded-width analogue of TableCycle. Every slot uses the
same control. The time bound counts one final unsuccessful attempt. -/
namespace ATL.Complexity.WideCycle
open Encoding Block Skip DecisionLink MenuSweep MenuStream MenuLayout MenuCall FrameEntry
open FieldGap WideLayout AlphabetLift

abbrev counter := extend 5 MenuCarry.carry
abbrev machine := DecisionCycle.loop WideField.machine counter

variable (k p q : Positive) (g : Word) (d : Menus k.val)

def limit (n : Nat) := WideField.budget (n+3)

def cost (n : Nat) := limit n + 2*n+4

def Runs (a : Word) (d : Menus k.val) (ds : Digits) (v w : Word) (out : Option Word)
    (budget : Nat) : Prop :=
  let l := context a
  ∃ t ≤ budget, ∃ j z, Call machine (pos l d+1)
    (up 5 (frame l ds (BitSlot.window (v ++ w) w))) t out.isSome j z ∧
      ∀ r, out = some r → j = pos l d+1 ∧ z = up 5 (frame l (fresh d) (BitSlot.window (v ++ w) r))

theorem run {ds : Digits} (h : Ready d ds) (v w : Word) (fuel : Nat)
    (lt : w.length / indexWidth q.val < fuel) :
    let a := headers k p q ++ g
    Runs k a d ds v w (scan q.val fuel ds w)
      (fuel*cost (a ++ (bits d ++ (v ++ w))).length) := by
  induction fuel generalizing ds v w with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    let a := headers k p q ++ g
    let l := context a
    let N := (a ++ (bits d ++ (v ++ w))).length
    have room : (bits d).length ≤ N := by simp [N]; omega
    have addr := addresses (headers k p q) g h
    have safe := WideLayout.safe g ds
    dsimp only [Runs]
    rw [scan,Nat.succ_mul]
    dsimp only [bind]
    cases e : readIndex q.val w with
    | none =>
      obtain ⟨t,le,j,z,x⟩ := WideField.invalid k p q _ v w safe e
      rw [WideLayout.length _ _ h] at le
      rw [addr,← WideLayout.window] at x
      rw [show dropValue (index q.val) w = none by simp [dropValue,index,e]]
      exact ⟨t,by unfold cost limit; omega,j,z,DecisionCycle.reject counter x,by simp⟩
    | some y =>
      obtain ⟨i,r⟩ := y
      let b := putIndex i []
      have eq : w = b ++ r := by rw [(readIndex_iff ..).mp e]; simp [b,← putIndex_append]
      have ok : dropValue (index q.val) w = some r := by simp [dropValue,index,e]
      obtain ⟨t,le,x⟩ := WideField.valid k p q _ v i r safe
      rw [← eq,WideLayout.length _ _ h] at le
      rw [← eq,addr,Int.add_sub_cancel,← WideLayout.window,← WideLayout.window] at x
      rw [show v ++ putIndex i [] ++ r = v ++ w by rw [List.append_assoc,eq]] at x
      obtain ⟨u,lu,c⟩ := MenuCall.step l (BitSlot.window (v ++ w) r) h
      have z := AlphabetLift.call 5 c
      rw [(show ((positive.seq k.val).bits d).length = (bits d).length from rfl)] at lu
      rw [ok,Option.bind_some]
      have cap : t+1+u+1 ≤ cost N := by
        change t ≤ limit N at le
        unfold cost; omega
      cases f : inc ds with
      | none =>
        rw [(last h f).2,f] at z
        exact ⟨t+1+u,by change _ ≤ n*cost N + cost N; omega,_,_,DecisionCycle.done x z,
          by intro y hy; cases hy; exact ⟨rfl,rfl⟩⟩
      | some es =>
        rw [result,f] at z
        have small : r.length / indexWidth q.val < n := by
          rw [consumed ok,Nat.add_comm,Nat.add_div_right _ (indexWidth_pos _)] at lt
          omega
        have tail := ih (more h f).1 (v ++ b) r small
        dsimp only [Runs] at tail
        rw [List.append_assoc v b,← eq] at tail
        obtain ⟨s,ls,j,o,y,post⟩ := tail
        change s ≤ n*cost N at ls
        exact ⟨t+1+u+1+s,by change _ ≤ n*cost N + cost N; omega,j,o,
          DecisionCycle.again x z y,post⟩

end ATL.Complexity.WideCycle
