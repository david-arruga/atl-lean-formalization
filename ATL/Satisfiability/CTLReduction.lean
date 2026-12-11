import ATL.CTL.Embedding
import ATL.Satisfiability.Input
import ATL.Deduction.Consistency

namespace ATL

/-- Prefix-tree payload budget: three bits per constructor, a fixed-width atom
index at a leaf, and k membership bits at a strategic constructor. Signature
headers and the cost of computing the translation are separate. -/
def InputFormula.payloadBits {k p : Nat} (atomWidth : Nat) : InputFormula k p → Nat
  | .atom _ => 3 + atomWidth
  | .neg f => 3 + f.payloadBits atomWidth
  | .disj f g => 3 + f.payloadBits atomWidth + g.payloadBits atomWidth
  | .next _ f | .always _ f => 3 + k + f.payloadBits atomWidth
  | .until _ f g => 3 + k + f.payloadBits atomWidth + g.payloadBits atomWidth

namespace CTL
private def bit : Quantifier → Vector Bool 1
  | .all => #v[false]
  | .somePath => #v[true]

private theorem members_bit (q : Quantifier) :
    InputFormula.members (bit q) = q.coalition := by
  funext a
  have eq : a = 0 := Subsingleton.elim _ _
  subst a
  apply propext
  cases q with
  | all => change (false = true ↔ False); decide
  | somePath => change (true = true ↔ True); decide

/-- Translate each CTL path quantifier into one coalition-membership bit. -/
def Formula.toInput {p : Nat} : Formula (Fin p) → InputFormula 1 p
  | .atom a => .atom a
  | .neg f => .neg f.toInput
  | .disj f g => .disj f.toInput g.toInput
  | .next q f => .next (bit q) f.toInput
  | .always q f => .always (bit q) f.toInput
  | .until q f g => .until (bit q) f.toInput g.toInput

theorem Formula.decode_toInput {p : Nat} (f : Formula (Fin p)) :
    f.toInput.decode = f.toATL := by
  induction f <;> simp_all [toInput, InputFormula.decode, toATL, members_bit]

/-- Same tags and atom width, with one bit for each path quantifier. -/
def Formula.payloadBits {p : Nat} (atomWidth : Nat) : Formula (Fin p) → Nat
  | .atom _ => 3 + atomWidth
  | .neg f => 3 + f.payloadBits atomWidth
  | .disj f g => 3 + f.payloadBits atomWidth + g.payloadBits atomWidth
  | .next _ f | .always _ f => 4 + f.payloadBits atomWidth
  | .until _ f g => 4 + f.payloadBits atomWidth + g.payloadBits atomWidth

theorem Formula.toInput_payloadBits {p : Nat} (f : Formula (Fin p)) (atomWidth : Nat) :
    f.toInput.payloadBits atomWidth = f.payloadBits atomWidth := by
  induction f <;> simp_all [toInput, payloadBits, InputFormula.payloadBits]

/-- Pointed finite serial Kripke satisfiability. -/
def FiniteSatisfiable {p : Nat} (f : Formula (Fin p)) : Prop :=
  ∃ q, ∃ edge : Fin q → Fin q → Prop, ∃ label : Fin q → Fin p → Prop,
    (∀ s, ∃ t, edge s t) ∧ ∃ s, f.Satisfies edge label s

/-- Realize a finite serial graph directly as a one-player finite table. Legal
proposals go to their chosen destination. Other proposals use a legal default. -/
private noncomputable def table {q p : Nat} (edge : Fin q → Fin q → Prop)
    (label : Fin q → Fin p → Prop) (serial : ∀ s, ∃ t, edge s t) : FiniteCGS 1 q p := by
  classical
  exact {
    players_pos := by decide
    moveCount := fun _ _ => q
    moves_pos := fun s _ => Nat.zero_lt_of_lt s.isLt
    label := label
    transition := fun s j => if edge s (j 0) then j 0 else (serial s).choose }

private theorem table_edge {q p : Nat} (edge : Fin q → Fin q → Prop)
    (label : Fin q → Fin p → Prop) (serial : ∀ s, ∃ t, edge s t) :
    (table edge label serial).toModel.Edge = edge := by
  classical
  funext s t
  apply propext
  constructor
  · rintro ⟨j,rfl⟩
    change Fin 1 → Fin q at j
    change edge s (if edge s (j 0) then j 0 else (serial s).choose)
    by_cases h : edge s (j 0)
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      exact (serial s).choose_spec
  · intro step
    refine ⟨fun _ => t, ?_⟩
    change (if edge s t then t else (serial s).choose) = t
    exact if_pos step

/-- The translation preserves and reflects finite satisfiability with exactly one
player in the target signature. Atom indices are copied without renaming. -/
theorem Formula.finiteSatisfiable_toInput {p : Nat} (f : Formula (Fin p)) :
    ATL.FiniteSatisfiable f.toInput.decode ↔ CTL.FiniteSatisfiable f := by
  rw [decode_toInput]
  constructor
  · rintro ⟨q,S,s,h⟩
    refine ⟨q,S.toModel.Edge,S.label,?_,s,?_⟩
    · intro t
      let j (a : Fin 1) := Classical.choice (S.toModel.actionNonempty t a)
      exact ⟨_,j,rfl⟩
    · rwa [S.toModel.satisfies_toATL] at h
  · rintro ⟨q,edge,label,serial,s,h⟩
    refine ⟨q,table edge label serial,s,?_⟩
    rw [Model.satisfies_toATL, table_edge]
    exact h

end CTL
end ATL
