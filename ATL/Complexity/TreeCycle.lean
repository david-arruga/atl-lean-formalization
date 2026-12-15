import ATL.Complexity.TokenMachine

/-! A token adds children, then the common pop discharges its parent.
The last pop transfers to an exact end-of-input check. -/
namespace ATL.Complexity.TreeCycle
open Encoding Block DecisionLink DecisionSeq TokenCall RowBank TreeScan

abbrev loop := DecisionCycle.loop TokenMachine.machine BankPop.machine

def endCheck : Machine 3 9 where
  start := 0
  answer p := if p == 0 then none else some (p == 1)
  transition _ x := ⟨if x == .blank then 1 else 2,x,.stay⟩

theorem check (u w : Word) :
    let s := Machine.initialTape (a := 9) (u ++ w)
    Call endCheck u.length s 1 w.isEmpty u.length s := by
  have h := TokenBranch.peek u w 0
  rw [BankStart.empty] at h
  cases w with
  | nil =>
    have x := InputCursor.unchanged (M := endCheck) (p := 0) (q := 1) (m := .stay) rfl
      (InputCursor.empty h) rfl
    rw [Motion.offset,Int.add_zero] at x
    exact ⟨_,x,rfl⟩
  | cons b w =>
    have x := InputCursor.unchanged (M := endCheck) (p := 0) (q := 2) (m := .stay) rfl
      (InputCursor.head h) (by cases b <;> rfl)
    rw [Motion.offset,Int.add_zero] at x
    exact ⟨_,x,rfl⟩

def step (n : Nat) := TokenMachine.ticks n + (4*n+10)

def Result (s : Word) (i j fuel : Nat) (out : Bool) :=
  ∃ t ≤ fuel * step s.length, ∃ b l v, Call loop i (supplied j s) t b l v ∧
    (if b then Call endCheck l v 1 out l v ∧
      (out = true → l = s.length ∧ v = Machine.initialTape s) else out = false)

theorem split {k p : Nat} {w r : Word} {d : Nat} (h : token k p w = some (d,r)) :
    ∃ b, w = b ++ r := by
  cases fields h with
  | atom a t => exact ⟨[false,false,false] ++ putIndex a [],by simp [← putIndex_append]⟩
  | neg => exact ⟨[false,false,true],rfl⟩
  | disj => exact ⟨[false,true,false],rfl⟩
  | next v _ => exact ⟨[false,true,true] ++ v.toList,by simp⟩
  | always v _ => exact ⟨[true,false,false] ++ v.toList,by simp⟩
  | «until» v _ => exact ⟨[true,false,true] ++ v.toList,by simp⟩

theorem iterate (k p : Positive) (g w : Word) (j fuel : Nat)
    (room : j+w.length ≤ (headWord k p g [] ++ w).length)
    (lt : w.length < fuel) :
    let u := headWord k p g []
    Result (u ++ w) u.length (j+1) fuel (run k.val p.val fuel (j+1) w) := by
  induction fuel generalizing g w j with
  | zero => omega
  | succ n ih =>
    let u := headWord k p g []
    let s := u ++ w
    have x := TokenMachine.spec k p g w (j+1)
    dsimp only at x
    obtain ⟨t,le,l,v,a,post⟩ := x (by omega)
    dsimp only [Result]
    rw [run,Nat.succ_mul n]
    cases e : token k.val p.val w with
    | none =>
      rw [e] at a
      exact ⟨t,by unfold step; omega,false,l,v,DecisionCycle.reject _ a,rfl⟩
    | some y =>
      obtain ⟨d,r⟩ := y
      obtain ⟨head,rfl⟩ := post d r e
      rw [e,show j+1+d = j+d+1 by omega] at a
      obtain ⟨b,eq⟩ := split e
      let g' := g ++ b
      let u' := headWord k p g' []
      have same : s = u' ++ r := by simp [s,u,u',g',eq,headWord]
      have len : s.length = u'.length+r.length := by rw [same,List.length_append]
      change l+r.length = s.length at head
      have cursor : l = u'.length := by omega
      have pop := BankPop.pop (j+d) u' r
      rw [← same,← cursor] at pop
      have decrease := decreases e j
      have progress' := (progress e).1
      change j+w.length ≤ s.length at room
      have cap : t+1+BankPop.ticks (j+d) u'.length+1 ≤ step s.length := by
        change t ≤ TokenMachine.ticks s.length at le
        unfold BankPop.ticks step
        omega
      dsimp only
      cases z : j+d with
      | zero =>
        rw [z] at a pop cap
        rw [BankStart.empty] at pop
        have endRun := check u' r
        rw [← same,← cursor] at endRun
        rw [TreeScan.run]
        refine ⟨_,by change _ ≤ n*step s.length + step s.length; omega,true,_,_,
          DecisionCycle.done a pop,?_⟩
        refine ⟨endRun,?_⟩
        intro done
        have empty := List.isEmpty_iff.mp done
        rw [empty,List.length_nil] at len
        exact ⟨by change l = (s.length : Int); omega,rfl⟩
      | succ m =>
        rw [z] at a pop cap
        have y := ih g' r m (by change _ ≤ (u' ++ r).length; rw [← same]; omega) (by omega)
        change Result (u' ++ r) u'.length (m+1) n _ at y
        rw [← same] at y
        obtain ⟨c,lc,ans,i,o,h,last⟩ := y
        rw [← cursor] at h
        exact ⟨_,by change _ ≤ n*step s.length + step s.length; omega,ans,i,o,
          DecisionCycle.again a pop h,last⟩

end ATL.Complexity.TreeCycle
