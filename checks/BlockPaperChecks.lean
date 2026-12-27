import ATL.Complexity.BlockPrimitiveReduction
import ATL.Complexity.BlockEndpoint

/-! Primitive falsity, a repeated zero index, nested implication,
immediate until and both sides of the one-letter image. -/
namespace ATL.Block.Paper.Tests
open Model.Moore Encoding Complexity Complexity.BlockWriter.Primitive

abbrev Closed := Expr (Fin 2) (Fin 0)
def bottom : Closed := .bot
def top : Closed := .imp bottom bottom
def first : Fin 2 → Prop := fun a => a = 0

def loop : Frame 2 Unit := ⟨fun _ _ => 1,fun _ _ => by decide,fun _ _ => ()⟩
def noneTrue : Unit → Fin 0 → Prop := fun _ _ => False

theorem yes : Sat (by decide : 0 < 2) top :=
  ⟨Unit,loop,noneTrue,(),fun h => h⟩
theorem no : ¬Sat (by decide : 0 < 2) bottom := by
  rintro ⟨_,_,_,_,h⟩
  exact h

example : wire bottom = (.atom 0 : InputFormula 2 1) := rfl
example : wire top = (.disj (.atom 0) (.atom 0) : InputFormula 2 1) := rfl
example : wire (Expr.atom (0 : Fin 2) : Expr (Fin 2) (Fin 2)) =
    (.atom 1 : InputFormula 2 3) := rfl
example : Sat (by decide : 0 < 2) (one top) := (equivalent _ _).mpr yes
example : ¬Sat (by decide : 0 < 2) (one bottom) := fun h => no ((equivalent _ _).mp h)
example : Marker.Single.language 2 (convert (inputWord top)) := by
  rw [inputWord,onTree _ (by decide)]
  exact (correct (by decide) top).mpr yes
example : ¬Marker.Single.language 2 (convert (inputWord bottom)) := by
  rw [inputWord,onTree _ (by decide)]
  exact fun h => no ((correct (by decide) bottom).mp h)
example : Sat (by decide : 0 < 2) (raise (tree (.until first bottom top)).decode) := by
  apply (paper _ _).mpr
  refine ⟨Unit,loop,noneTrue,(),?_⟩
  apply ((loop.model noneTrue).reachUntil_unfold ..).mpr
  exact Or.inl (fun h => h)
example : ¬Sat (by decide : 0 < 2) (raise (tree (.always first bottom)).decode) := by
  intro h
  obtain ⟨S,F,V,s,e⟩ := (paper _ _).mp h
  exact ((F.model V).safe_postfixed e).1

example (f : Formula (Fin 2) Nat) :
    (named f).support = f.support :=
  funext fun a => propext (named_support f a)
example (w : Word) : (BlockWriter.writer w).length ≤ BlockWriter.bound w.length :=
  BlockWriter.length w

example : total (inputWord top) = outputWord top := total_eq (by decide) top
example : sourceLanguage (by decide : 0 < 2) (inputWord top) := ⟨0,top,rfl,yes⟩
example : ¬sourceLanguage (by decide : 0 < 2) (inputWord bottom) := by
  rw [← total_iff,total_eq (by decide),correct (by decide)]
  exact no

-- A negation in the right operand is allowed only in the core encoding.
def bad : InputFormula 2 1 := .disj (.atom 0) (.next #v[true,false] (.neg (.atom 0)))
example : FlatSAT.shape (encodeFormula ⟨2,1,bad⟩) := FlatSAT.framed _ (by decide)
example : ¬valid (encodeFormula ⟨2,1,bad⟩) := by
  rw [validTree bad (by decide)]
  decide
example : total (encodeFormula ⟨2,1,bad⟩) = [false] := by
  have n : ¬valid (encodeFormula ⟨2,1,bad⟩) := by rw [validTree bad (by decide)]; decide
  rw [total,if_neg n]

example {k : Nat} (pos : 0 < k) : InEXPTIME (BlockWriter.singleton pos) ∧
    HardWriter.Hard (BlockWriter.singleton pos) := BlockWriter.complete pos

end ATL.Block.Paper.Tests
