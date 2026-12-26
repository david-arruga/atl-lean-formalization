import ATL.Complexity.ATSClauseBits

namespace ATL.Complexity.ATSClauses.BitTests
open Encoding

private def huge : Instance 1000000000 1 :=
  ⟨fun _ i => (999999999,i == 0),by decide⟩
private def tiny : Instance 1 1 :=
  ⟨fun _ i => (0,i == 0),by decide⟩
private def clash : Instance 1000000000 2 :=
  ⟨fun j _ => (999999999,j == 0),by decide⟩
private def holes : Instance 1000000000 1 :=
  ⟨fun _ i => (if i == 1 then 123 else 999999999,true),by decide⟩

#guard (ids huge).length == 3
#guard (ids clash).length == 6
#guard (slot holes 999999999).val == 0
#guard (slot holes 123).val == 1
#guard (restore holes 2).val == 999999999
#guard ((compact holes).clause 0 2).1.val == 0
#guard (numbered (compact huge)).players.val == 4
#guard (numbered (compact clash)).players.val == 7
#guard reductionWord huge == reductionWord tiny
#guard (reductionWord huge).length ≤ bitBudget 3 1
#guard (reductionWord clash).length ≤ bitBudget 6 2
#guard (Listed.Wire.decode (reductionWord huge)).map (fun s => s.players.val) == some 4
#guard (Listed.Wire.decode (reductionWord clash)).map (fun s => s.states.val) == some 17
#guard (numbered (compact huge)).compile.map modelCheck == some true

example : ¬ Satisfiable (compact clash) := by
  rw [compact_sat]
  rintro ⟨v,h⟩
  obtain ⟨i,p⟩ := h 0
  obtain ⟨j,q⟩ := h 1
  change v 999999999 = true at p
  change v 999999999 = false at q
  exact Bool.noConfusion (p.symm.trans q)

end ATL.Complexity.ATSClauses.BitTests
