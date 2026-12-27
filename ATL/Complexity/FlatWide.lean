import ATL.Complexity.FlatFullHardness

/-! Relate the marked binary language to the independent seven-constructor syntax. The paper grammar has X, U and R and excludes primitive G. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
abbrev Wide := ATSWide.Tree

def propositional : Wide k p → Prop
  | .atom _ => True
  | .neg f => propositional f
  | .disj f g => propositional f ∧ propositional g
  | _ => False

def paper : Wide k p → Prop
  | .atom _ => True
  | .neg f => paper f
  | .disj f g => paper f ∧ paper g
  | .next _ f => propositional f
  | .always _ _ => False
  | .until _ f g | .release _ f g => propositional f ∧ propositional g

def uses : Wide k p → Fin k → Prop
  | .atom _, _ => False
  | .neg f, i => uses f i
  | .disj f g, i => uses f i ∨ uses g i
  | .next c f, i | .always c f, i => InputFormula.members c i ∨ uses f i
  | .until c f g, i | .release c f g, i => InputFormula.members c i ∨ uses f i ∨ uses g i

theorem prop_read (f : Tree k p) : propositional (ATSWide.read f) ↔ Flat.propOnly f.decode := by
  induction f <;> simp [ATSWide.read,InputFormula.decode,propositional,Flat.propOnly, *]
  split <;> simp [propositional]

theorem paper_read (f : Tree k p) : paper (ATSWide.read f) ↔ flat true f := by
  induction f <;> simp [ATSWide.read,paper,flat,prop_read, *]
  split <;> simp [paper,prop_read]

theorem uses_read (f : Tree k p) (i : Fin k) :
    uses (ATSWide.read f) i ↔ f.decode.support i := by
  induction f <;> simp [ATSWide.read,InputFormula.decode,uses,Formula.support, *]
  split <;> simp [uses, *]

theorem prop_pack (a : Fin p) (f : Wide k p) :
    Flat.propOnly (ATSWide.pack a f).decode ↔ propositional f := by
  induction f <;> simp [ATSWide.pack,InputFormula.decode,propositional,Flat.propOnly, *]

theorem paper_pack (a : Fin p) (f : Wide k p) :
    flat true (ATSWide.pack a f) ↔ paper f := by
  induction f <;> simp [ATSWide.pack,ATSWide.bottom,paper,flat,InputFormula.decode,Flat.propOnly,prop_pack, *]

theorem uses_pack (a : Fin p) (f : Wide k p) (i : Fin k) :
    (ATSWide.pack a f).decode.support i ↔ uses f i := by
  induction f <;> simp [ATSWide.pack,ATSWide.bottom,uses,InputFormula.decode,Formula.support, *]

end ATL.Complexity.FlatSAT.Temporal
