import ATL.Complexity.ATSPromiseIndex

/-! Extract the three dimensions, start index and remaining input.
Only the binary word is wired, even for an indexed family of sources. -/
namespace ATL.Complexity.ATSPromise
open Encoding Listed ATSRetained.Family

def body (s : Source) :=
  (Wire.rows s.players s.atoms s.states).bits s.rows ++ putTree s.formula []

theorem layout (s : Source) : Wire.encode s =
    putHeader s.players.val (putHeader s.atoms.val (putHeader s.states.val
      (putIndex s.start [] ++ body s))) := by
  simp only [Wire.encode,Wire.frame,Wire.prefixOf,Field.positive,Block.positive,Field.dest,
    Block.index,body,List.append_assoc,← putHeader_append,List.nil_append]

theorem fields {X : Type} {C : Context X} (s : X → Source)
    (h : Emit C (fun x => Wire.encode (s x))) :
    Num C (fun x => (s x).players.val) ∧ Num C (fun x => (s x).atoms.val) ∧
    Num C (fun x => (s x).states.val) ∧ Num C (fun x => (s x).start.val) ∧
    Emit C (fun x => body (s x)) := by
  simp only [layout] at h
  obtain ⟨k,u⟩ := Header.read h
  obtain ⟨p,v⟩ := Header.read u
  obtain ⟨q,w⟩ := Header.read v
  exact ⟨k,p,q,Address.read (i:=fun x => (s x).start) (w:=fun x => body (s x)) q w⟩

noncomputable def decoded (x : Query) : Source := Classical.choose x.proof

theorem decoded_spec (x : Query) :
    Wire.encode (decoded x) = x.word ∧ (decoded x).Valid ∧ ATSOnWords.Atomic (decoded x) := by
  have a := Classical.choose_spec x.proof
  exact ⟨((Wire.decode_iff ..).mp a.1).symm,a.2⟩

theorem prefixFields :
    Num inputs (fun x => (decoded x).players.val) ∧ Num inputs (fun x => (decoded x).atoms.val) ∧
    Num inputs (fun x => (decoded x).states.val) ∧ Num inputs (fun x => (decoded x).start.val) ∧
    Emit inputs (fun x => body (decoded x)) := by
  apply fields decoded
  have e (x : Query) := (decoded_spec x).1
  simp only [e]
  exact question

end ATL.Complexity.ATSPromise
