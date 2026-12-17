import ATL.Complexity.SATInput
import ATL.Complexity.HeaderSequence

/-! Positive unary fields for supplied SAT. The formula grammar requires
an atom even when the formula has no strategic occurrences. -/
namespace ATL.Complexity.SATHeaders
open Encoding Block DecisionLink InputCursor

def prefixBits (k p : Positive) := positive.bits k ++ positive.bits p

theorem read_iff (w r : Word) :
    HeaderSequence.read 2 w = some r ↔ ∃ k p, w = prefixBits k p ++ r := by
  constructor
  · simp only [HeaderSequence.read,bind,Option.bind_eq_some_iff,Option.some.injEq]
    rintro ⟨⟨k,u⟩,h,⟨p,v⟩,g,e⟩
    dsimp only at g e
    rw [(positive.exactRead ..).mp h,(positive.exactRead ..).mp g,e]
    exact ⟨k,p,(List.append_assoc ..).symm⟩
  · rintro ⟨k,p,rfl⟩
    simp [prefixBits,HeaderSequence.read,roundTrip]

theorem word (k p : Positive) (f : InputFormula k.val p.val) :
    encodeFormula ⟨k.val,p.val,f⟩ = prefixBits k p ++ putTree f [] := by
  simp [prefixBits,positive,encodeFormula,putFormula,← putHeader_append]

theorem reject {w : Word} (h : HeaderSequence.read 2 w = none) :
    SATInput.parse w = none := by
  cases e : SATInput.parse w with
  | none => rfl
  | some x =>
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    have read := (read_iff ..).mpr
      ⟨⟨x.players,pos⟩,⟨x.atoms,x.atoms_pos⟩,word _ _ x.tree⟩
    rw [h] at read
    contradiction

theorem advance {a : Nat} {s : Tape a} (k p : Positive) (r : Word)
    (h : At s 0 (prefixBits k p ++ r)) :
    let d := k.val+1+(p.val+1)
    Call (HeaderSequence.machine a 2) 0 s d true d s ∧ At s d r := by
  obtain ⟨_,cursor,run⟩ := HeaderSequence.success h ((read_iff ..).mpr ⟨k,p,rfl⟩)
  have len : (prefixBits k p).length = k.val+1+(p.val+1) := by
    simp [prefixBits,positive,putHeader_length]
  rw [List.length_append,Nat.add_sub_cancel,len,Int.zero_add] at cursor run
  exact ⟨run,cursor⟩

end ATL.Complexity.SATHeaders
