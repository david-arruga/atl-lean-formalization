import ATL.Model.CoalitionRounds
import ATL.Model.FixedCoalitionTest

namespace ATL.Checks.CoalitionRounds
open FixedCoalitionTest Model.Refinement

def states : List State :=
  [none,some (false,false),some (false,true),some (true,false),some (true,true)]

theorem covered (s : State) : s ∈ states := by
  rcases s with _ | ⟨i,j⟩
  · decide
  · cases i <;> cases j <;> decide

theorem retained (n : Nat) :
    round (model false) (model true) (· = A) (· = A) n none none :=
  survives _ _ _ _ ((bisimulation _ _ _ _).mpr fixed) n _ _ ⟨rfl,rfl⟩

theorem eliminated :
    ¬ round (model false) (model true) (· = complement) (fun _ => False) 25 none none := by
  intro h
  obtain ⟨R,c,r⟩ := (greatest (model false) (model true) (· = complement) (fun _ => False)
    states states covered covered none none).mp h
  exact no_complement r c.agree (c.forth complement rfl)

theorem duplicateCover :
    let G := model false
    let H := model true
    let R := round G H (· = A) (· = A)
    R 30 = R 31 :=
  stable _ _ _ _ (none::states) states (fun x => List.mem_cons_of_mem _ (covered x)) covered

end ATL.Checks.CoalitionRounds
