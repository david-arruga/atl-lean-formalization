import ATL.Complexity.BankPop

/-! A uniform outer loop. A failed row stops immediately. Each
successful row pays one pop and at most two transfer ticks. -/
namespace ATL.Complexity.RowIteration
open Encoding Block Skip DecisionLink RowBank

abbrev row := GapControl.sim WideRow.machine 1
abbrev machine := DecisionCycle.loop row BankPop.machine

def stepCost (n : Nat) := 40*(n+5)^4*(n+2) + (4*n+8)

def Runs (s : Word) (i j : Nat) (out : Option Word) :=
  ∃ t ≤ j*stepCost s.length, ∃ l v,
    Call machine i (supplied j s) t out.isSome l v ∧
      ∀ r, out = some r → l+r.length = s.length ∧ v = Machine.initialTape s

variable (k p q : Positive)

theorem one (g w : Word) (j : Nat)
    (room : j+1 ≤ (FieldGap.headers k p q ++ g ++ w).length) :
    let a := FieldGap.headers k p q ++ g
    let s := a ++ w
    let out := RowScan.row k.val p.val q.val w
    ∃ t ≤ 40*(s.length+5)^4*(s.length+2), ∃ l v,
      Call row a.length (supplied (j+1) s) t out.isSome l v ∧
      ∀ r, out = some r → l+r.length = s.length ∧ v = supplied (j+1) s := by
  obtain ⟨t,le,x⟩ := compatible k p q g w (j+1)
  exact ⟨t,Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.add_le_add_right room 2)),x⟩

theorem run (g w : Word) (j : Nat) (room : j+1 ≤ (FieldGap.headers k p q ++ g ++ w).length) :
    let a := FieldGap.headers k p q ++ g
    Runs (a ++ w) a.length (j+1) (many (RowScan.row k.val p.val q.val) (j+1) w) := by
  induction j using Nat.strongRecOn generalizing g w with
  | ind j ih =>
    let a := FieldGap.headers k p q ++ g
    let s := a ++ w
    obtain ⟨t,le,l,v,x,post⟩ := one k p q g w j room
    dsimp only [Runs]
    rw [many,Nat.succ_mul j]
    dsimp only
    cases e : RowScan.row k.val p.val q.val w with
    | none =>
      rw [e] at x
      exact ⟨t,by unfold stepCost; omega,l,v,DecisionCycle.reject _ x,by simp⟩
    | some r =>
      obtain ⟨head,rfl⟩ := post r e
      rw [e] at x
      rw [Option.bind_some]
      obtain ⟨y,eq⟩ := (RowScan.exact_row ..).mp e
      let g' := g ++ y.bits
      let a' := FieldGap.headers k p q ++ g'
      have split : s = a' ++ r := by simp [s,a,a',g',eq,rowBlock]
      have len : s.length = a'.length + r.length := by rw [split,List.length_append]
      change l+r.length = s.length at head
      have pop := BankPop.pop j a' r
      rw [← split,← show l = (a'.length : Int) by omega] at pop
      have bound : t+1+BankPop.ticks j a'.length+1 ≤ stepCost s.length := by
        change t ≤ 40*(s.length+5)^4*(s.length+2) at le
        change j+1 ≤ s.length at room
        unfold BankPop.ticks stepCost
        omega
      change ∃ t ≤ j*stepCost s.length+stepCost s.length, ∃ i z,
        Call machine a.length (supplied (j+1) s) t _ i z ∧ _
      cases j with
      | zero =>
        rw [BankStart.empty] at pop
        exact ⟨_,by omega,_,_,DecisionCycle.done x pop,
          by intro b eb; cases eb; exact ⟨head,rfl⟩⟩
      | succ j =>
        have recRun := ih j (by omega) g' r (by change j+1 ≤ (a' ++ r).length; rw [← split]; exact Nat.le_of_succ_le room)
        change Runs (a' ++ r) a'.length (j+1) _ at recRun
        rw [← split] at recRun
        obtain ⟨u,lu,i,z,b,post'⟩ := recRun
        rw [← show l = (a'.length : Int) by omega] at b
        exact ⟨_,by omega,i,z,DecisionCycle.again x pop b,post'⟩

end ATL.Complexity.RowIteration
