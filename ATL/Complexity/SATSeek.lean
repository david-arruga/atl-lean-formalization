import ATL.Complexity.SATPins

/-! Find a flag anywhere in the input, including its end blank.
The search first passes the two auxiliary bits on the way to −3. -/
namespace ATL.Complexity.SATSeek
open SATPins DecisionLink DecisionSeq TickPath Encoding

def seek (k : Key) : Machine 6 alphabet where
  start := 0
  answer q := if q == 5 then some true else none
  transition q z := match q.val with
    | 0 => ⟨1,z,.left⟩
    | 1 => if value z == .blank then ⟨2,z,.right⟩ else ⟨1,z,.left⟩
    | 2 => ⟨3,z,.right⟩
    | 3 => ⟨4,z,.right⟩
    | _ => if has k z then ⟨5,z,.stay⟩ else ⟨4,z,.right⟩

variable (x : FormulaInput) (p : Pins) (k : Key)
local notation "s" => store p (SATIndex.result x)

private theorem back (i : Nat) (le : i ≤ (encodeFormula x).length) :
    Path (seek k) ⟨1,(i : Int)-1,s⟩ (i+5) ⟨4,0,s⟩ := by
  induction i with
  | zero =>
    have a : Path (seek k) ⟨1,-1,s⟩ 1 ⟨1,-2,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp only [seek,data,SATMarks.contents]; rfl)
    have b : Path (seek k) ⟨1,-2,s⟩ 1 ⟨1,-3,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp only [seek,data,SATMarks.contents]; rfl)
    have c : Path (seek k) ⟨1,-3,s⟩ 1 ⟨2,-2,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl
        (by simp only [seek,data,SATMarks.contents]; rfl)
    have d : Path (seek k) ⟨2,-2,s⟩ 1 ⟨3,-1,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl rfl
    have e : Path (seek k) ⟨3,-1,s⟩ 1 ⟨4,0,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl rfl
    have all := join a (join b (join c (join d e)))
    exact all
  | succ i ih =>
    have a : Path (seek k) ⟨1,i,s⟩ 1 ⟨1,(i : Int)-1,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by
        simp only [seek,data,SATMarks.unchanged,Machine.initialTape_get _ _ le]
        rfl)
    rw [show ((i+1 : Nat) : Int)-1 = i by omega,show i+1+5 = 1+(i+5) by omega]
    exact join a (ih (by omega))

theorem find (i j : Nat) (le : i ≤ (encodeFormula x).length) (atKey : p k = some j) :
    Call (seek k) i s (i+6+j+1) true j s := by
  have a : Path (seek k) ⟨0,i,s⟩ 1 ⟨1,(i : Int)-1,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have sweep (n : Nat) (h : n ≤ j) : Path (seek k) ⟨4,0,s⟩ n ⟨4,n,s⟩ := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      have b : Path (seek k) ⟨4,n,s⟩ 1 ⟨4,(n : Int)+1,s⟩ :=
        InputCursor.unchanged (m := .right) rfl rfl (by
          simp [seek,flag,atKey,show j ≠ n by omega])
      rw [Int.natCast_add,Int.natCast_one]
      exact join (ih (by omega)) b
  have c : Path (seek k) ⟨4,j,s⟩ 1 ⟨5,j,s⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp [seek,flag,atKey])
  rw [show i+6 = 1+(i+5) by omega]
  exact ⟨5,join (join (join a (back x p k i le)) (sweep j (Nat.le_refl _))) c,rfl⟩

end ATL.Complexity.SATSeek
