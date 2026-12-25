import ATL.Complexity.SerialMaps
import ATL.Encoding.Instructions

/-! Local recognition for the serial AX/AG language. An instruction
test alone needs a separate complete parse with the one-player header. -/
namespace ATL.Complexity.SerialMaps
open Encoding Instructions
variable {p : Nat}

def allowed : Op 1 p → Bool
  | .atom _ | .neg | .disj => true
  | .next m | .always m => decide (m = #v[false])
  | .until _ => false

theorem local_iff (t : InputFormula 1 p) :
    t = (candidate t).toInput ↔ (code t).all allowed = true := by
  induction t with
  | next m t ih | always m t ih =>
    have e : (CTL.Formula.next .all (candidate t)).toInput =
        .next #v[false] (candidate t).toInput := rfl
    have d : (CTL.Formula.always .all (candidate t)).toInput =
        .always #v[false] (candidate t).toInput := rfl
    simp [code, allowed, candidate, e, d, ih]
  | _ => simp_all [candidate, CTL.Formula.toInput, code, allowed]

theorem loaded (t : InputFormula 1 p) :
    (load 1 p (putTree t [])).map (fun os => os.all allowed) =
      some ((code t).all allowed) := by
  simp [load_tree]

theorem guard (t : InputFormula 1 p) :
    encodeFormula ⟨1,p,t⟩ = SerialHardness.code (candidate t) ↔
      (code t).all allowed = true := by
  rw [← local_iff]
  constructor
  · intro h
    have x := congrArg decodeFormula h
    rw [SerialHardness.code, decodeFormula_encode, decodeFormula_encode] at x
    have inj (a b : InputFormula 1 p) (e : FormulaInput.mk 1 p a = ⟨1,p,b⟩) : a = b := by cases e; rfl
    exact inj _ _ (Option.some.inj x)
  · intro h
    exact congrArg (fun u => encodeFormula ⟨1,p,u⟩) h

theorem checked (out : Output) (t : InputFormula 1 p) :
    translate out (encodeFormula ⟨1,p,t⟩) =
      if (code t).all allowed then out (candidate t) else [] := by
  rw [translate, decodeFormula_encode]
  simp only [guard]

theorem width_rejected (out : Output) (x : FormulaInput) (h : x.players ≠ 1) :
    translate out (encodeFormula x) = [] := by
  rw [translate, decodeFormula_encode]
  apply if_neg
  intro eq
  have q := congrArg decodeFormula eq
  rw [SerialHardness.code, decodeFormula_encode, decodeFormula_encode] at q
  exact h (congrArg FormulaInput.players (Option.some.inj q))

theorem parse_rejected (out : Output) {w : Word} (h : decodeFormula w = none) :
    translate out w = [] := by rw [translate,h]

end ATL.Complexity.SerialMaps
