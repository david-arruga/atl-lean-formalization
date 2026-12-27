import ATL.Complexity.SingleReading

/-! Literal reading, including empty support, malformed tails and
the distinction between one available name and one occurring name. -/
namespace ATL.Complexity.SingleLiteral.Diagnostic
open Block.Paper BlockWriter.Primitive SingleArena Encoding

def truth : Expr (Fin 2) (Fin 1) := .imp .bot .bot
def one : Expr (Fin 2) (Fin 1) := .atom 0
theorem pos : 0 < 2 := by decide
def D : Arena 2 Unit Unit :=
  ⟨fun _ _ _ => True,fun _ _ => ⟨(),trivial⟩,fun _ _ => ()⟩

example : language false pos (inputWord truth) :=
  (onTree pos truth).mpr ⟨nofun,Unit,Unit,D,fun _ _ => False,(),fun h => h⟩

example : ¬ language true pos (inputWord truth) :=
  fun h => ((onTree pos truth).mp h).1 rfl ⟨trivial,trivial⟩

example : language true pos (inputWord one) :=
  (onTree pos one).mpr ⟨fun _ => id,Unit,Unit,D,fun _ _ => True,(),trivial⟩

example (strict : Bool) : ¬ language strict pos (inputWord (.bot : Expr (Fin 2) (Fin 1))) := by
  intro h
  obtain ⟨_,_,_,_,_,x⟩ := ((onTree pos _).mp h).2
  exact x

example (s : Bool) : ¬ language s pos (inputWord (.atom 0 : Expr (Fin 2) (Fin 2))) :=
  wrong pos _ (.inr (by decide))

example (s : Bool) : ¬ language s pos (inputWord (.atom 0 : Expr (Fin 1) (Fin 1))) :=
  wrong pos _ (.inl (by decide))

example (s b : Bool) (xs : Word) : ¬ language s pos (inputWord one ++ b :: xs) :=
  trailing pos _ b xs

example (s : Bool) : ¬ language s pos (encodeFormula ⟨2,2,.neg (.atom 1)⟩) := by
  intro h
  obtain ⟨f,e,p⟩ := shape pos h
  rw [decodeFormula_encode,Option.some.injEq] at e
  injection e with _ _ h
  subst f
  contradiction

end ATL.Complexity.SingleLiteral.Diagnostic
