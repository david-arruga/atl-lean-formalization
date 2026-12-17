import ATL.Complexity.SATDigitQuery

/-! Inspect the rank argument itself. Two adjacent separators encode
zero and distinguish the target of the spare negative digit. -/
namespace ATL.Complexity.SATDigitZero
open SATDigitLayout SATDigitQuery SATProfileRepeat DecisionLink TickPath TrackProduct

def probe : Machine 7 1 where
  start := 0
  answer q := if q.val < 5 then none else some (q == 5)
  transition q z := match q.val with
    | 0 => ⟨1,z,.right⟩
    | 1 => ⟨2,z,.right⟩
    | 2 => ⟨if z == SATProfileStrip.sep then 3 else 4,z,.left⟩
    | 3 => ⟨5,z,.left⟩
    | _ => ⟨6,z,.left⟩

def machine : Test := ⟨_,aux (lift (plain D 1) probe)⟩

theorem read (j : Nat) : Call probe 0 (arg j 0) 4 (decide (j = 0)) 0 (arg j 0) := by
  let s := arg j 0
  have p : Path probe ⟨0,0,s⟩ 1 ⟨1,1,s⟩ := InputCursor.unchanged (m := .right) rfl rfl rfl
  have q : Path probe ⟨1,1,s⟩ 1 ⟨2,2,s⟩ := InputCursor.unchanged (m := .right) rfl rfl rfl
  have e : (s 2 == SATProfileStrip.sep) = decide (j = 0) := by
    unfold s arg
    rw [SATProfileStrip.zero]
    cases j <;> rfl
  have r : Path probe ⟨2,2,s⟩ 1 ⟨if j = 0 then 3 else 4,1,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl (by simp only [probe,e,decide_eq_true_eq]; rfl)
  cases j with
  | zero =>
    have z : Path probe ⟨3,1,s⟩ 1 ⟨5,0,s⟩ := InputCursor.unchanged (m := .left) rfl rfl rfl
    exact ⟨5,join (join (join p q) r) z,rfl⟩
  | succ j =>
    have z : Path probe ⟨4,1,s⟩ 1 ⟨6,0,s⟩ := InputCursor.unchanged (m := .left) rfl rfl rfl
    exact ⟨6,join (join (join p q) r) z,rfl⟩

theorem call (ds : List Nat) (w a m j : Nat) :
    Runs machine (board ds w a m j []) (decide (j = 0)) 4 :=
  ⟨_,Nat.le_refl _,TrackProduct.call (plain 1 E) (SATProfileStrip.frame [] [] w ds)
    (TrackProduct.call (plain D 1) (middle w a m []) (read j))⟩

end ATL.Complexity.SATDigitZero
