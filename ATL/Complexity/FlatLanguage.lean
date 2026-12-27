import ATL.Complexity.FlatQuery

/-! The flat next problem uses the common formula input. Non-fragment
and malformed words have no witness. The player namespace may contain
unused positions, so tight satisfaction is applied to the support. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}

def language (w : Word) :=
  ∃ x, decodeFormula w = some x ∧ Flat.nextOnly x.tree.decode ∧ x.tree.decode.TightSatisfiable

theorem onInput (x : FormulaInput) :
    language (encodeFormula x) ↔ Flat.nextOnly x.tree.decode ∧ x.tree.decode.TightSatisfiable := by
  simp [language]

def output (r t : Nat) (a : Fin (p+(r+t))) (f : CNF.Form (p+(r+t))) :=
  encodeFormula ⟨r+t,p+(r+t),query r t a f⟩

theorem valuation (x : Fin p → Bool) (y : Fin r → Bool) (z : Fin t → Bool) :
    Flat.valuation (fun i => x i = true) (fun i => Flat.union y z i = true) =
      fun i => bits x y z i = true := by
  funext i
  simp only [Flat.valuation,bits,Flat.union]
  split <;> rfl

theorem correct (pos : 0 < r+t) (a : Fin (p+(r+t))) (f : CNF.Form (p+(r+t))) :
    language (output r t a f) ↔ holds p r f := by
  rw [output,onInput,restrict_iff]
  dsimp only
  rw [query_decode,and_iff_right (Flat.flat _ _ (matrixProp a f)),← Flat.three_iff pos _ (matrixProp a f)]
  simp only [Flat.three,valuation,matrixEval]

def resized (e : m = p+(r+t)) (f : CNF.Form m) : CNF.Form (p+(r+t)) := e ▸ f

theorem resized_iff (e : m = p+(r+t)) (f : CNF.Form m) :
    holds p r (resized e f) ↔ holds p r f := by
  subst m
  rfl

def print (p r : Nat) (f : CNF.Form m) (b : p+r ≤ m) (z : 0 < r) :=
  output (p:=p) r (m-(p+r)) ⟨0,by omega⟩ (resized (by omega) f)

theorem print_iff (f : CNF.Form m) (b : p+r ≤ m) (z : 0 < r) :
    language (print p r f b z) ↔ holds p r f := by
  rw [print,correct (by omega),resized_iff]

end ATL.Complexity.FlatSAT
