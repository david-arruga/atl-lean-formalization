import ATL.Encoding.ListedRequestComparison

/-! Compare both request schedules on the redundant-choice family. -/
namespace ATL.Checks.ListedRequests
open Encoding Encoding.Listed.Wire Encoding.Listed.Wire.Pull Schedule

theorem small :
    let w := encode (Growth.source 0)
    extra .direct w = 108 ∧ extra .buffered w = 136 := by
  dsimp only
  rw [(family_cost 0).1,(family_cost 0).2]
  decide

theorem large :
    let w := encode (Growth.source 10)
    extra .direct w = 271614 ∧ extra .buffered w = 204618 := by
  dsimp only
  rw [(family_cost 10).1,(family_cost 10).2]
  decide

def runCase (n : Nat) :=
  let w := encode (Growth.source n)
  let a := Schedule.execute .direct w
  let b := Schedule.execute .buffered w
  let k := n+1
  let pass := (List.range 2).flatMap fun i => (List.range k).map fun j => (i,j)
  let expected := (List.range 2).flatMap fun i =>
    (i,0) :: (List.replicate (2^n+1) ((List.range k).map fun j => (i,j))).flatten
  a.1 == b.1 && a.1 == Directory.executeFlat w &&
  a.2.external == expected && b.2.external == pass &&
  b.2.internal == expected && a.2.internal.isEmpty &&
  a.2.charge == expected.length * (2*Directory.bits (2*(k+1))+2) &&
  b.2.charge == pass.length * (2*Directory.bits (2*(k+1))+2)

/-- info: true -/
#guard_msgs in
#eval (List.range 11).all runCase

end ATL.Checks.ListedRequests
