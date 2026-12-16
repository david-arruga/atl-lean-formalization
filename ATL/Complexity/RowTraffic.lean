import ATL.Complexity.WalkTraffic
import ATL.Complexity.RowPrograms

/-! Exact traffic for a complete row, measured on the program
trace from its initial instruction through the first halt. -/
namespace ATL.Complexity.RowTraffic
open WordPath WalkCode WalkTraffic ActiveMenus
variable {q B : Nat} (d : PrefixMachine.Config q) (c : EndpointPair.Cursor)
  (xs : List Entry) (v : PrefixRow.Valid d c B xs)
include v

theorem exactTransfers (t : PrefixMachine.Stack) :
    let z := encode d ⟨.down d.height 0,t,⟨c,0⟩⟩ WordISA.zero
    let fee := count (args d) d.row.keep
    ∃ n ≤ 88*volume xs, (cpu d).halt (iterate (cpu d).tick n z) = true ∧
      (∀ j, j < n → (cpu d).halt (iterate (cpu d).tick j z) = false) ∧
      fee writes n z = 4*volume xs ∧ fee reads n z = volume xs*d.row.keep.toNat := by
  obtain ⟨n,k,u,f,p⟩ := RowPrograms.walk d c xs v t
  refine ⟨n,k,by rw [result p]; rfl,first p,?_⟩
  have a := totals (args d) d.row.keep n
    (encode d ⟨.down d.height 0,t,⟨c,0⟩⟩ WordISA.zero)
  have e := result p
  unfold cpu WordISA.machine at e
  dsimp only at e
  rw [e] at a
  simpa [stored,loaded,progress,fetched,encode,(EndpointLeaf.counts ..).1,
    EndpointLeaf.length] using a

end ATL.Complexity.RowTraffic
