import ATL.Complexity.ATSValidityBound
import ATL.Complexity.ATSQueryBound
import ATL.Encoding.GuardedCube

namespace ATL.Complexity.ATSValidity.Tests
open Encoding Guarded ATSClauses.CNF

/- A small exhaustive SAT responder for the diagnostic only.
The charged adapter is the row writer, independent of this
choice of how to obtain answers to the CNF queries. -/
private def solve {n : Nat} (f : Form n) :=
  (Cube.vertices n).any fun v => f.all fun c => c.any fun l => v l.1 == l.2

private theorem solved {n : Nat} (f : Form n) : solve f = true ↔ Sat f := by
  simp only [solve,List.any_eq_true,List.all_eq_true,beq_iff_eq,Cube.vertices_mem,true_and]
  rfl

private def small (x : Listed.Source) : ATSOracle.Service x := fun c t s =>
  let b := ATSQuery.write (x.rows s) (fun i => c[i.val]) (fun i => t[i.val])
  (solve b.out,b.cost)

private theorem test_exact (x : Listed.Source) : Decides x (small x) := by
  intro c t s
  simp only [ATSOracle.view,small,ATSQuery.write_out,solved]

private def two (l r : List (Fin 2)) : Listed.Row 2 1 2 where
  labels := #v[false]
  moves a := [if a == 0 then l else r]
  positive _ := Nat.succ_pos _

private def good : Listed.Row 2 1 2 where
  labels := #v[true]
  moves a := if a == 0 then [[0,0],[1],[1]] else [[0,1],[0,1]]
  positive a := by split <;> decide

private def overlap : Listed.Row 2 1 2 where
  labels := #v[true]
  moves a := if a == 0 then [[0,1],[]] else [[0,1]]
  positive a := by split <;> decide

private def source (r : Listed.Row 2 1 2) : Listed.Source where
  players := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := 0
  rows s := if s == 0 then two [0] [0] else r
  formula := .atom 0

private def yes (r : Listed.Row 2 1 2) :=
  (validate (source r) (small (source r))).out

private def totalRow (r : Listed.Row 2 1 2) :=
  (inhabited (source r) (small (source r))).out

#guard !(both (0 : Fin 2) 1 [[0],[1]]).out
#guard (both (0 : Fin 2) 1 [[],[1,0,1]]).out
#guard !(shared 0 1 good).out
#guard (shared 0 1 overlap).out
#guard yes good
#guard yes (two [0,0] [0,0,0])
#guard yes (two [0,1] [0])
#guard !yes (two [0] [1])
#guard !yes (two [] [1])
#guard !yes (two [1,0] [0,1])
#guard !yes overlap
#guard !totalRow (two [0] [1])
#guard (unique (two [0] [1])).out
#guard totalRow (two [0,1] [0,1])
#guard !(unique (two [0,1] [0,1])).out
#guard !totalRow overlap
#guard !(unique overlap).out
#guard (requests (source overlap) (small (source overlap))).toList.map
  (fun e => e.receipt.1) == [false,true]

example : yes good = true ↔ (source good).Valid := correct _ _ (test_exact _)
example : ¬ (source (two [0] [1])).Valid := by
  rw [← correct _ _ (test_exact _)]
  decide

example (x : Listed.Source) :
    (validate x (small x)).cost ≤ 100*(ATSOracle.size x+1)^3 +
        x.states.val*(24*(Listed.Wire.encode x).length) :=
  cost _ _ _ (fun c t s => ATSQuery.write_bound x s (fun a => c[a.val]) (fun i => t[i.val]))

end ATL.Complexity.ATSValidity.Tests
