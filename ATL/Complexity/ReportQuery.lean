import ATL.Complexity.DirectoryCall

/-! A selected row and an instruction cursor suffice on an indexed stack.
The report and all boundary pins are computed on the same tape. -/
namespace ATL.Complexity.ReportQuery
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open DecisionSeq

abbrev machine := follow (follow DirectoryCall.machine BoundaryCall.machine) StackReport.machine

theorem call (c : Vector Bool x.players.val) (r : Report x.states.val)
    (h : MaskBoundary.Strategic x i c) (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 60*(N+2)^3, Call machine i (DirectoryCall.input x s (r :: st)) t
      (atS (RegionPass.next x c r) s) A (IndexedQuery.output x s r (r :: st)) := by
  have site := (MaskSite.strategic x i c h).1
  obtain ⟨_,_,_,_,_,l⟩ := BoundaryPositions.order x s i site
  obtain ⟨a,b,p⟩ := DirectoryCall.call x s i (r :: st) site
  have q := BoundaryCall.call x s i st site r
  obtain ⟨u,v,z⟩ := StackReport.call x s i r st h cap
  have small : 2*DirectoryCall.cost N + (2*i+11) ≤ 10*(N+2)^2 := by
    unfold DirectoryCall.cost
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_left_comm _ 2]
    omega
  have sq : 2*(N+2)^2 ≤ (N+2)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨_,by omega,pass (pass p q) z⟩

end ATL.Complexity.ReportQuery
