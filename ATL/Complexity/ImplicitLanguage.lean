import ATL.Complexity.ImplicitWire
import ATL.Complexity.ImplicitComparison

/-! Total word languages. A one-step question uses an atomic
target. Its encoding is also a full model-checking instance. -/
namespace ATL.Complexity.Implicit.Wire
open Encoding Guarded

def Holds (w : Word) :=
  ∃ x, decode w = some x ∧ x.model.Satisfies x.formula.decode x.start

def Pre (w : Word) :=
  ∃ x, decode w = some x ∧ ∃ c a, x.formula = .next c (.atom a) ∧
    x.model.cpre (InputFormula.members c) (fun t => (x.rows t).labels[a.val] = true) x.start

theorem on_source (x : Query) : Holds (encode x) ↔ x.model.Satisfies x.formula.decode x.start := by
  simp [Holds]

def step (s : Guarded.Input) (c : Vector Bool s.players.val) (a : Fin s.atoms.val) : Query :=
  ⟨s,.next c (.atom a)⟩

theorem same (s : Guarded.Input) (c : Vector Bool s.players.val) (a : Fin s.atoms.val) :
    Pre (encode (step s c a)) ↔ Holds (encode (step s c a)) := by
  erw [on_source]
  change _ ↔ s.model.Satisfies (.next (InputFormula.members c) (.atom a)) s.start
  erw [Model.satisfies_next_iff_cpre]
  simp only [Pre,roundTrip,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,u,b,e,h⟩
    cases e
    exact h
  · exact fun g => ⟨_,rfl,c,a,rfl,g⟩

open Boolean
variable {k : Nat} (c : Assignment k) (f : Boolean.Formula k) (h : 0 < k)

def printQuery := encode (step (game f h) (Vector.ofFn c) (0 : Fin 1))

theorem reduction :
    (Pre (printQuery c f h) ↔ truth c f) ∧ (Holds (printQuery c f h) ↔ truth c f) := by
  unfold printQuery
  erw [same,and_self,on_source]
  have e : InputFormula.members (Vector.ofFn c) = fun i => c i = true := by
    funext i
    simp [InputFormula.members]
  change (game f h).model.Satisfies (.next (InputFormula.members (Vector.ofFn c))
    (.atom (0 : Fin 1))) (0 : Fin 2) ↔ _
  erw [e]
  exact Boolean.next c f h

end ATL.Complexity.Implicit.Wire
