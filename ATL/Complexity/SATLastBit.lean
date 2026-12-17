import ATL.Complexity.SATLastSlot

/-! Save the current source before searching for the last slot. The
offset walk starts at the reference mask but cleanup returns to the
saved source, including when both addresses coincide. -/
namespace ATL.Complexity.SATLastBit
open Encoding SATCanvas SATRegisterAddress SATRegisterTape SATRegisterPins SATRegisterEqual
open SATSlotCoverage SATSlotLogic SATChildView DecisionLink DecisionSeq TypeElimination.Voting

def machine : Test := ⟨_,follow setup (follow SATRankReturn.rewind (follow SATLastSlot.seek
  (follow SATRankReturn.jump (follow SATRegisterOffset.walk
    (BooleanLink.machine (fun y _ => y) (liftPins SATRegisterBit.bit) SATRegisterBit.cleanup)))))⟩
def clock (n : Nat) := SATRegisterBit.clock n+n+4+SATLastSlot.cost n

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)

theorem call (i : Nat) (hi : i < B) (h : 0 < (slots x.tree).length) (u : Fin x.players) :
    Runs machine i (input x a b u.val) (SATRegisterTeams.inside x (SATLastSlot.last x h) u)
      (clock B) := by
  let k := u.val
  let pins := state (some k) i 0
  let s := SATRegisterTape.tape x a b pins
  obtain ⟨_,ht,p⟩ := begin_call x a b (some k) i hi
  have back := SATChildQueries.parent (SATQueryTape.stack x b pins)
    (SATLocalSweep.restore x a i (by omega) (by omega))
  obtain ⟨_,hs,j,g,addr,seek⟩ := SATLastSlot.found x a b pins h
  have lt : j+3+k < B := SATRegisterOwner.inside x addr u
  have hop (l : Int) : Call SATRankReturn.hop l s 1 true (l+1) s :=
    ⟨1,InputCursor.unchanged (m := .right) rfl rfl rfl,rfl⟩
  have go : Call SATRankReturn.jump j s 3 true (j+3 : Nat) s := by
    rw [show (↑(j+3 : Nat) : Int) = j+1+1+1 by omega]
    exact pass (hop j) (pass (hop _) (hop _))
  obtain ⟨_,hu,q⟩ := SATRegisterOffset.offset x a b k i k 0 (j+3) (by omega) (by omega) (by omega)
  obtain ⟨_,hv,r⟩ := SATRegisterBit.clear x a b i k (j+3+k) (by omega) (by omega) (by omega)
  have := Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : k+1 ≤ B+1))
  unfold SATRegisterTeams.inside
  rw [← SATRegisterOwner.bit x addr u]
  exact ⟨_,by unfold clock SATRegisterBit.clock; omega,pass p (pass back (pass seek (pass go
    (pass q (BooleanLink.call (fun y _ => y) (SATRegisterBit.read x a b _ _ lt) r)))))⟩

end ATL.Complexity.SATLastBit
