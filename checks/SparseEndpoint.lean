import ATL.Complexity.SparseMasks
import ATL.Satisfiability.SingleGuard

/-! Inspect a proper two-player coalition, a second coalition of
the same support size, an overlapping mask, a distant repeated atom
and a distinct name. The payload after the player count may be empty
or unterminated only on rejected inputs. -/
namespace ATL.Complexity.Sparse.Regression
open Encoding SingleArena Block.Paper

def outer (i : Fin 3) := i ≠ 0
def inner (i : Fin 3) := i ≠ 1
def other (i : Fin 3) := i ≠ 2

def formula (b : Nat) : Expr (Fin 3) Nat :=
  .until outer (.next inner (.atom (2^100))) (.always other (.atom b))

example : Masks.trace 1 (target (formula 0)) =
    [outer] ++ List.replicate (Block.width 9) inner ++ [other] := by
  have a : outer ≠ Block.empty := fun h =>
    (show ¬ Block.empty (1 : Fin 3) from id) (h ▸ (show outer 1 by unfold outer; decide))
  have b : inner ≠ Block.empty := fun h =>
    (show ¬ Block.empty (0 : Fin 3) from id) (h ▸ (show inner 0 by unfold inner; decide))
  have c : other ≠ Block.empty := fun h =>
    (show ¬ Block.empty (0 : Fin 3) from id) (h ▸ (show other 0 by unfold other; decide))
  rw [Masks.exact]
  simp [formula,Masks.trace,Masks.entry,a,b,c,nodes]

example : oneName true (formula (2^100)) := by
  simp [formula,uses,oneName]

example (s : Bool) : ¬ single s (by decide : 0 < 3) (inputWord (formula 0)) := by
  rw [onSingle]
  rintro ⟨⟨h,_⟩,_⟩
  have e := h 0 (2^100) (by simp [uses,formula]) (by simp [uses,formula])
  exact (by decide : 0 ≠ (2^100 : Nat)) e

example (s : Bool) (k : Nat) (_pos : 0 < k) : oneName s (target (.bot : Expr (Fin k) Nat)) :=
  sole s (SingleLiteral.occurs _)

example (k : Nat) : oneName false (.bot : Expr (Fin k) Nat) := by simp [oneName,uses]
example (k : Nat) : ¬ oneName true (.bot : Expr (Fin k) Nat) := by simp [oneName,uses]

theorem short (v : Word) (h : v.length < 5) : translate v = [false] := by
  apply rejected
  rintro ⟨k,pos,f,rfl⟩
  rw [length] at h
  cases f <;> simp only [cost] at h <;> omega

example : translate [] = [false] := short _ (by decide)
example : translate [true,false] = [false] := short _ (by decide)
example : translate [true,false,true] = [false] := short _ (by decide)

example : translate [true,false,true,true,false] =
    inputWord (target (.atom 0 : Expr (Fin 1) Nat)) := by
  have e : inputWord (.atom 0 : Expr (Fin 1) Nat) = [true,false,true,true,false] := by
    rw [inputWord,raw,rename,bits,tokens]; rfl
  rw [← e,translate_tree (by decide : 0 < 1)]

example (k m : Nat) (pos : 0 < k) :
    Satisfiable pos (.always Guard.empty Guard.top) ∧
    ¬ Satisfiable pos (.always Guard.empty (Guard.both (Guard.mark m) Guard.top)) :=
  Guard.contrast pos m

example (s : Bool) (k : Nat) (pos : 0 < k) :
    InEXPTIME (single s pos) ∧ HardWriter.Hard (single s pos) := singleComplete s pos

example (s : Bool) (k : Nat) (pos : 0 < k) :
    HardWriter.Reduces (language pos) (single s pos) := selfReduction s pos

end ATL.Complexity.Sparse.Regression
