import ATL.Complexity.ImplicitValue

/-! The whole verifier reads one packet. The selected row, mask and target column are derived from the source. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding Guarded ATSPromise ATSRetained.Family

open Access

def formulaBits (r : Request) := putTree (.next r.mask (.atom r.target)) []

theorem view : Frame bank Request.game formulaBits := by
  have t : Emit bank (fun r => r.packet.word) := reindex Request.packet ports.1
  have e (r : Request) : r.packet.word = Wire.frame.bits r.game ++ formulaBits r :=
    (Wire.decode_iff ..).mp r.decoded
  simp only [e] at t
  exact Access.frame t

theorem queryBits : Emit bank (fun r => r.mask.toList) ∧ Num bank (fun r => r.target.val) := by
  have d : Emit bank (fun r => r.mask.toList ++ putTree (.atom r.target : InputFormula r.game.players.val _) []) :=
    ATSCell.cut (constant bank 3) view.tail
  have a : Num bank (fun r => r.mask.toList.length) := by
    simpa only [Vector.length_toList] using view.players
  obtain ⟨m,h⟩ := ATSCell.separate a d
  have b : Emit bank (fun r => putIndex r.target []) := ATSCell.cut (constant bank 3) h
  have e : Emit bank (fun r => putIndex r.target [] ++ []) := by simpa using b
  exact ⟨m,(Address.read (i:=Request.target) view.atoms e).1⟩

theorem columnBits : Emit bank (fun r => (column (region r)).toList) := by
  apply emitColumn (u:=region) view.states
  exact (view.up view.states).region (i:=fun u => u.2) (j:=fun u => u.1.target)
    (index view.states) (lift view.states queryBits.2)

theorem answerBit : Bit bank answer := by
  have t := view.atRow (i:=fun r => r.game.start) view.start
  have d := (columns (r:=row) view.atoms t).2
  have l : Emit bank (fun r => r.packet.left) := reindex Request.packet ports.2.1
  have b : Emit bank (fun r => r.packet.right) := reindex Request.packet ports.2.2
  have h := value (r:=row) (c:=Request.mask) (goal:=fun r => column (region r))
    view.players view.states (fun r => r.game.players.property) (fun r => r.game.states.property)
    d queryBits.1 l b columnBits
  have e (r : Request) : resultBit (row r) r.mask (column (region r)) r.packet.left r.packet.right =
      answer r := by
    simp only [resultBit,column,Vector.getElem_ofFn]
    rfl
  simpa only [e] using h

theorem verifier : Physical := Upper.split Validate.syntaxTest answerBit

theorem complete : InSigma2P Wire.Pre ∧ ∀ L, InSigma2P L → HardWriter.Reduces L Wire.Pre :=
  complete_of_matrix verifier

end ATL.Complexity.Implicit.Upper
