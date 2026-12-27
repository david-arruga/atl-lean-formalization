import ATL.Complexity.SingleOccurrence
import ATL.Complexity.PortPreimage

/-! Literal one-letter membership on all words, with either occurrence
policy. The input header has two index slots, zero for falsity and
one for the variable. Neither malformed inputs nor unused extra slots
can witness membership. -/
namespace ATL.Complexity.SingleLiteral
open Encoding Block.Paper BlockWriter.Primitive SingleArena
open ATSRetained.Family
variable {k : Nat} (strict : Bool)

open Classical in
noncomputable def filterWord (w : Word) : Word :=
  if guard strict w then total w else [false]

theorem timed : HardWriter.Timed (filterWord strict) := by
  let C := source 0 0 0
  have h : Emit C id := input C (some ATSOracleTape.Setup.Axis.word)
  have e : Emit C (filterWord strict) :=
    Marker.chooseWord (guardTest h strict) (StackPort.output h totalTimed) (fixed _ _)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp e)
  unfold filterWord
  split
  · rw [BlockWriter.Primitive.total,if_neg (show ¬valid [] from fun h => Bool.false_ne_true h.1.1)]
    decide
  · decide

theorem correct (pos : 0 < k) (w : Word) :
    Marker.Single.language k (filterWord strict w) ↔ language strict pos w := by
  constructor
  · intro h
    unfold filterWord at h
    split at h
    · rename_i test
      obtain ⟨p,f,rfl,sat⟩ := (total_iff pos _).mp h
      obtain ⟨rfl,occ⟩ := (check strict pos f).mp test
      exact ⟨f,rfl,occ,(printed_iff pos f).mpr sat⟩
    · obtain ⟨⟨v,e⟩,_⟩ := h
      cases k <;> simp [putHeader] at e
  · rintro ⟨f,rfl,occ,sat⟩
    rw [filterWord,if_pos ((check strict pos f).mpr ⟨rfl,occ⟩),total_iff pos]
    exact ⟨_,f,rfl,(printed_iff pos f).mp sat⟩

theorem membership (pos : 0 < k) : InEXPTIME (language strict pos) :=
  StackPort.preimage ⟨filterWord strict,timed strict,correct strict pos⟩ (Marker.Single.membership k)

end ATL.Complexity.SingleLiteral
