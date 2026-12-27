import ATL.Complexity.SingleMembership

/-! Exact acceptance and rejection for the literal grammar. The
decoder consumes the whole word including both signature headers. -/
namespace ATL.Complexity.SingleLiteral
open Encoding Block.Paper BlockWriter.Primitive SingleArena
variable {k p : Nat} {strict : Bool} (pos : 0 < k)

theorem injective {f g : Expr (Fin k) (Fin p)} (h : inputWord f = inputWord g) : f = g := by
  have e := congrArg decodeFormula h
  rw [inputWord,inputWord,decodeFormula_encode,decodeFormula_encode,Option.some.injEq] at e
  injection e with _ _ t
  exact wire_injective t

theorem onTree (f : Expr (Fin k) (Fin 1)) :
    language strict pos (inputWord f) ↔ (strict = true → ¬ closed f) ∧ printed pos f := by
  constructor
  · rintro ⟨g,e,h⟩
    exact (injective e).symm ▸ h
  · exact fun h => ⟨f,rfl,h⟩

theorem onRaised (f : InputFormula k 1) :
    language strict pos (inputWord (raise f.decode)) ↔ Model.Moore.ConcurrentSat pos f.decode := by
  rw [onTree,and_iff_right (fun _ => occurs f.decode),printed_iff,raise_sat]

theorem shape {w : Word} (h : language strict pos w) :
    ∃ f : InputFormula k 2, decodeFormula w = some ⟨k,2,f⟩ ∧ (parse f).isSome := by
  obtain ⟨f,rfl,_⟩ := h
  exact ⟨wire f,decodeFormula_encode _,by rw [parse_wire]; rfl⟩

theorem wrong {n : Nat} (f : InputFormula n p) (e : n ≠ k ∨ p ≠ 2) :
    ¬ language strict pos (encodeFormula ⟨n,p,f⟩) := by
  intro h
  obtain ⟨_,u,_⟩ := shape pos h
  rw [decodeFormula_encode,Option.some.injEq] at u
  exact e.elim (fun h => h (congrArg FormulaInput.players u))
    (fun h => h (congrArg FormulaInput.atoms u))

theorem trailing (x : FormulaInput) (b : Bool) (r : Word) :
    ¬ language strict pos (encodeFormula x ++ b :: r) := by
  intro h
  obtain ⟨_,e,_⟩ := shape pos h
  rw [decodeFormula_trailing] at e
  contradiction

end ATL.Complexity.SingleLiteral
