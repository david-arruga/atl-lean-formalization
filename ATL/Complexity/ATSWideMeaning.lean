import ATL.Complexity.ATSWideSyntax

/-! Interpretation by the strategic operations of the same model.
The marker belongs to a separate language on words. No equation
between Release and a core ATL connective is assumed. -/
namespace ATL.Complexity.ATSWide
open Encoding
variable {k p : Nat} {S : Type} (M : Model (Fin k) S (Fin p))

def meaning : Tree k p → S → Prop
  | .atom a => fun s => M.label s a
  | .neg f => fun s => ¬ meaning f s
  | .disj f g => fun s => meaning f s ∨ meaning g s
  | .next c f => M.cpre (InputFormula.members c) (meaning f)
  | .always c f => M.safe (InputFormula.members c) (meaning f)
  | .until c f g => M.reachUntil (InputFormula.members c) (meaning f) (meaning g)
  | .release c f g => M.release (InputFormula.members c) (meaning f) (meaning g)

def read : InputFormula k p → Tree k p
  | .atom a => .atom a
  | .neg f => .neg (read f)
  | .disj f g => .disj (read f) (read g)
  | .next c f => .next c (read f)
  | .always c f => .always c (read f)
  | .until c f g =>
    if marked f then .release c (read f) (read g) else .until c (read f) (read g)

theorem falseAt (a : Fin p) (s : S) : ¬meaning M (read (bottom a)) s := by
  simp [meaning,read,bottom]

theorem pack_sound (a : Fin p) (f : Tree k p) :
    meaning M (read (pack a f)) = meaning M f := by
  induction f with
  | «until» c f g ih jh =>
    have e : meaning M (read (.neg (.neg (pack a f)))) = meaning M f := by
      funext s
      simp [read,meaning,ih]
    simp only [pack,read,marked,Bool.false_eq_true,if_false,meaning,jh]
    simp only [read,meaning] at e
    rw [e]
  | release c f g ih jh =>
    have e : (fun s => meaning M (read (bottom a)) s ∨ meaning M (read (pack a f)) s) =
        meaning M f := by
      funext s
      simp [falseAt,ih]
    simp only [pack,read,marked,if_true,meaning,jh,e]
  | _ => simp only [pack,read,meaning, *]

def Holds (w : Word) : Prop :=
  ∃ x : Listed.Source, Listed.Wire.decode w = some x ∧
    ∃ ok : x.Valid, meaning (ATSOracle.model x ok) (read x.formula) x.start

end ATL.Complexity.ATSWide
