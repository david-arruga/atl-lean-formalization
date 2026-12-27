import ATL.Complexity.FlatPaper

/-! Translate original G to Release using a contradiction over an existing atom. The translation preserves every support bit and strategic depth. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

def contradiction (a : Fin p) : Wide k p :=
  .neg (.disj (.atom a) (.neg (.atom a)))

def translate (a : Fin p) : Tree k p → Wide k p
  | .atom i => .atom i
  | .neg f => .neg (translate a f)
  | .disj f g => .disj (translate a f) (translate a g)
  | .next c f => .next c (translate a f)
  | .always c f => .release c (contradiction a) (translate a f)
  | .until c f g => .until c (translate a f) (translate a g)

theorem prop_translate (a : Fin p) (f : Tree k p) :
    propositional (translate a f) ↔ Flat.propOnly f.decode := by
  induction f <;> simp [translate,propositional,Flat.propOnly,InputFormula.decode, *]

theorem paper_translate (a : Fin p) (f : Tree k p) :
    paper (translate a f) ↔ flat false f := by
  induction f <;> simp [translate,paper,flat,prop_translate,contradiction,propositional, *]

theorem uses_translate (a : Fin p) (f : Tree k p) (i : Fin k) :
    uses (translate a f) i ↔ f.decode.support i := by
  induction f <;> simp [translate,uses,InputFormula.decode,Formula.support,contradiction, *]

theorem release_bottom (M : Model (Fin n) S (Fin p)) (c : Fin n → Prop) (a : Fin p) (P : S → Prop) :
    M.release c (ATSWide.meaning M (contradiction a)) P = M.safe c P := by
  funext s
  apply propext
  simp [Game.release,Game.ReleaseOn,Game.safe,contradiction,ATSWide.meaning]

theorem translate_eq (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p)) (a : Fin p) (f : Tree k p) :
    eval false σ M f = ATSWide.meaning M (rename σ (translate a f)) := by
  induction f with
  | next c g ih =>
    funext s
    simp only [translate,rename,ATSWide.meaning,members_image,eval,ih]
    exact propext (M.strategic_next_iff_cpre _ _ _)
  | always c g ih =>
    have e : rename σ (contradiction a) = contradiction a := rfl
    funext s
    simp only [translate,rename,ATSWide.meaning,members_image,eval,ih,e,release_bottom]
    rfl
  | _ =>
    funext s
    simp only [translate,rename,ATSWide.meaning,members_image,eval, *] <;> rfl

end ATL.Complexity.FlatSAT.Temporal
