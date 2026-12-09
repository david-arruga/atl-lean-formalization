import ATL.Semantics

/-!
The finite concurrent game structure of Alur, Henzinger and Kupferman
(2002), §2.1, with states and atoms enumerated. Player and action indices
use Lean's zero-based `Fin`; adding one gives the numbering in the article.
-/
namespace ATL

/-- A finite CGS with k players, q states and p observable propositions. -/
structure FiniteCGS (k q p : Nat) where
  players_pos : 0 < k
  label : Fin q → Fin p → Prop
  moveCount : Fin q → Fin k → Nat
  moves_pos : ∀ s a, 0 < moveCount s a
  transition : (s : Fin q) → ((a : Fin k) → Fin (moveCount s a)) → Fin q

/-- Interpret the AHK transition table in the model used to evaluate ATL formulas. -/
def FiniteCGS.toModel {k q p : Nat} (S : FiniteCGS k q p) : Model (Fin k) (Fin q) (Fin p) where
  Action s a := Fin (S.moveCount s a)
  actionNonempty s a := ⟨⟨0, S.moves_pos s a⟩⟩
  next := S.transition
  label := S.label

end ATL
