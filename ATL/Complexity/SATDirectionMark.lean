import ATL.Complexity.SATWitnessClock

/-! Independent signed continuation marker. Its position and sign
survive every profile. Only the enclosing call installs and clears it. -/
namespace ATL.Complexity.SATDirectionMark
open DecisionLink TickPath

def empty : Tape 0 := fun _ => .blank
def mark (i : Nat) (b : Bool) : Tape 0 := fun j => if j = i then .input b else .blank

def write (z : Symbol 0) : Machine 2 0 where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ _ := ⟨1,z,.stay⟩

def seek : Machine 3 0 where
  start := 0
  answer q := if q == 0 then none else some (q == 2)
  transition _ z := match z with
    | .input b => ⟨if b then 2 else 1,z,.stay⟩
    | _ => ⟨0,z,.right⟩

variable (i : Nat) (b : Bool)

theorem put : Call (write (.input b)) i empty 1 true i (mark i b) := by
  refine ⟨1,?_,rfl⟩
  exact TickPath.step (M := write (.input b)) (x := ⟨0,i,empty⟩) rfl

theorem clear : Call (write .blank) i (mark i b) 1 true i empty := by
  have eq : (write .blank).tick ⟨0,i,mark i b⟩ = ⟨1,i,empty⟩ := by
    change Config.mk (1 : Fin 2) (i : Int) (fun j => if j = i then .blank else mark i b j) = _
    congr 1
    funext j
    by_cases h : j = i <;> simp [mark,empty,h]
  refine ⟨1,?_,rfl⟩
  rw [← eq]
  exact TickPath.step rfl

theorem find : Call seek 0 (mark i b) (i+1) b i (mark i b) := by
  have walk (j : Nat) (le : j ≤ i) :
      Path seek ⟨0,0,mark i b⟩ j ⟨0,j,mark i b⟩ := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      apply join (ih (by omega))
      exact InputCursor.unchanged (m := .right) rfl
        (show mark i b j = .blank by exact if_neg (by omega)) rfl
  refine ⟨if b then 2 else 1,join (walk i (by omega)) ?_,by cases b <;> rfl⟩
  exact InputCursor.unchanged (m := .stay) rfl
    (show mark i b i = .input b by simp [mark]) rfl

end ATL.Complexity.SATDirectionMark
