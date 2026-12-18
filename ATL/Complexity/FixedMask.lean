import ATL.Complexity.FixedDecision
import ATL.Complexity.SuppliedComplete
import ATL.Satisfiability.Support

/-! The reduction uses only universal path modalities. Empty coalitions
have empty support at every width, including under negation. -/
namespace ATL.Complexity.FixedMask
open HardLogic HardFragment Encoding
variable {p r n a : Nat}

def widen (r : Nat) : F p → InputFormula r p
  | .atom x => .atom x
  | .neg f => .neg (widen r f)
  | .disj f g => .disj (widen r f) (widen r g)
  | .next _ f => .next (Vector.replicate r false) (widen r f)
  | .always _ f => .always (Vector.replicate r false) (widen r f)
  | .until _ f g => .until (Vector.replicate r false) (widen r f) (widen r g)

theorem one (f : F p) (h : Small f) : widen 1 f = f.toInput := by
  induction f with
  | next q f ih | always q f ih =>
    cases q <;> simp [Small] at h
    rw [widen,ih h]
    rfl
  | _ => simp_all [Small,widen,CTL.Formula.toInput]

theorem empty (f : F p) (x : Fin 1) : ¬ (widen 1 f).decode.support x := by
  induction f <;> simp_all [widen,InputFormula.decode,Formula.support,InputFormula.members]

theorem rename (f : F p) (i : Fin 1 → Fin r) :
    (widen 1 f).decode.renamePlayers i = (widen r f).decode := by
  have mask : Formula.imagePlayers i (InputFormula.members (Vector.replicate 1 false)) =
      InputFormula.members (Vector.replicate r false) := by
    funext x
    simp [Formula.imagePlayers,InputFormula.members]
  induction f <;> simp_all [widen,InputFormula.decode,Formula.renamePlayers]

theorem transfer (pos : 0 < r) (f : F p) (h : Small f) :
    FiniteSatisfiable (widen r f).decode ↔ CTL.FiniteSatisfiable f := by
  let i : Fin 1 → Fin r := fun _ => ⟨0,pos⟩
  rw [← rename f i,← CTL.Formula.finiteSatisfiable_toInput,← one f h]
  have e := empty f
  simpa only [Formula.renamePlayers_id] using
    (Formula.strict_extensions_iff (f := (widen 1 f).decode) (i := i) (j := id)
      (fun x _ hx => (e x hx).elim) (fun _ _ _ _ eq => eq)
      ⟨⟨0,pos⟩,fun x hx => (e x hx).elim⟩ ⟨0,fun x hx => (e x hx).elim⟩)

def target (r : Nat) (M : Machine n a) (k : Nat) (w : Word) :=
  encodeFormula ⟨r,_,widen r (HardReduction.encode M w ((w.length+2)^k))⟩

theorem correct (pos : 0 < r) (M : Machine n a) (k : Nat) (w : Word) :
    FixedDecision.language r (target r M k w) ↔
      CTL.FiniteSatisfiable (HardReduction.encode M w ((w.length+2)^k)) := by
  simp only [FixedDecision.language,target,fixedSAT,onFormula_encode,Bool.and_eq_true,
    decide_eq_true_eq,true_and,FormulaInput.sat_iff]
  exact transfer pos _ (fragment ..)

end ATL.Complexity.FixedMask
