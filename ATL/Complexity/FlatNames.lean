import ATL.Complexity.FlatFragment

/-! Tight names are exactly the union of all printed masks. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def member (w : Word) (i : Fin k) := ATSCell.bit (w.drop 3) i.val = true

def named (k p : Nat) (w : Word) (i : Fin k) :=
  ¬ every k p w (fun u => maskTag u → ¬ member u i)

def grand (k p : Nat) (w u : Word) := ∀ i : Fin k, named k p w i → member u i

theorem payload (c : Vector Bool k) (v : Word) (i : Fin k) :
    ATSCell.bit (c.toList ++ v) i.val = true ↔ InputFormula.members c i := by
  unfold ATSCell.bit InputFormula.members
  have t : i.val < c.toList.length := by simp
  simp [List.getElem?_append_left t]

theorem member_eq (c : Vector Bool k) (f : Tree k p) (r : Word) :
    member (putTree (.next c f) r) = InputFormula.members c := by
  funext i; exact propext (payload c _ i)

theorem named_eq (f : Tree k p) (r : Word) (i : Fin k) :
    named k p (putTree f r) i ↔ f.decode.support i := by
  unfold named
  rw [every_eq]
  suffices visit (fun u => maskTag u → ¬ member u i) f r ↔ ¬ f.decode.support i by simp [this]
  induction f generalizing r <;> simp only [visit, *] <;>
    simp [InputFormula.decode,Formula.support,putTree,maskTag,tagAt,member,payload,not_or]

end ATL.Complexity.FlatSAT
