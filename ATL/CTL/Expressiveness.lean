import ATL.CTL.Embedding

/-! Every serial CTL graph has a one-player realization. On two-player
games the underlying graph alone cannot recover the power of a named player. -/
namespace ATL.CTL
variable {State Atom : Type}

/-- A single player chooses the next state together with a proof of legality. -/
def onePlayer (edge : State → State → Prop) (serial : ∀ s, ∃ t, edge s t)
    (label : State → Atom → Prop) : Model Unit State Atom where
  Action s _ := {t // edge s t}
  actionNonempty s _ := by obtain ⟨t,h⟩ := serial s; exact ⟨⟨t,h⟩⟩
  next _ j := (j ()).val
  label := label

theorem onePlayer_edge (edge : State → State → Prop) (serial : ∀ s, ∃ t, edge s t)
    (label : State → Atom → Prop) : (onePlayer edge serial label).Edge = edge := by
  funext s t
  apply propext
  constructor
  · rintro ⟨j, rfl⟩
    exact (j ()).property
  · intro step
    exact ⟨fun _ => ⟨t, step⟩, rfl⟩

theorem onePlayer_satisfies (edge : State → State → Prop) (serial : ∀ s, ∃ t, edge s t)
    (label : State → Atom → Prop) (f : Formula Atom) :
    (onePlayer edge serial label).Satisfies f.toATL = f.Satisfies edge label := by
  rw [Model.satisfies_toATL, onePlayer_edge]
  rfl

/-- On a one-player signature every coalition is empty or grand. -/
private noncomputable def quantifierOf (C : Unit → Prop) : Quantifier := by
  classical exact if C () then .somePath else .all

private theorem coalition_quantifierOf (C : Unit → Prop) : (quantifierOf C).coalition = C := by
  classical
  funext a
  cases a
  by_cases h : C () <;> simp [quantifierOf, h, Quantifier.coalition]

/-- Reverse translation on one-player games. Membership of the player in
a predicate-valued coalition is selected by classical logic. -/
noncomputable def ofOnePlayerATL : ATL.Formula Unit Atom → Formula Atom
  | .atom p => .atom p
  | .neg f => .neg (ofOnePlayerATL f)
  | .disj f g => .disj (ofOnePlayerATL f) (ofOnePlayerATL g)
  | .next C f => .next (quantifierOf C) (ofOnePlayerATL f)
  | .always C f => .always (quantifierOf C) (ofOnePlayerATL f)
  | .until C f g => .until (quantifierOf C) (ofOnePlayerATL f) (ofOnePlayerATL g)

theorem toATL_ofOnePlayerATL (f : ATL.Formula Unit Atom) : (ofOnePlayerATL f).toATL = f := by
  induction f <;> simp_all [ofOnePlayerATL, Formula.toATL, coalition_quantifierOf]

theorem ofOnePlayerATL_satisfies (M : Model Unit State Atom) (f : ATL.Formula Unit Atom) :
    (ofOnePlayerATL f).Satisfies M.Edge M.label = M.Satisfies f := by
  rw [← M.satisfies_toATL, toATL_ofOnePlayerATL]

namespace Control

/-- Two agents can each choose a bit; only the designated agent's bit
determines the next state. The sole atom observes this state. -/
def game (owner : Bool) : Model Bool Bool Unit where
  Action _ _ := Bool
  actionNonempty _ _ := ⟨false⟩
  next _ j := j owner
  label s _ := s = true

private theorem edge_eq (owner : Bool) : (game owner).Edge = fun _ _ => True := by
  funext s t
  exact propext ⟨fun _ => trivial, fun _ => ⟨fun _ => t, rfl⟩⟩

theorem ctl_agrees (f : Formula Unit) :
    f.Satisfies (game false).Edge (game false).label =
    f.Satisfies (game true).Edge (game true).label := by
  rw [edge_eq, edge_eq]
  rfl

def canSet : ATL.Formula Bool Unit := .next (fun a => a = true) (.atom ())

theorem canSet_iff (owner s : Bool) : (game owner).Satisfies canSet s ↔ owner = true := by
  change (game owner).Satisfies (.next _ _) s ↔ _
  rw [Model.satisfies_next_iff_cpre]
  constructor
  · rintro ⟨m, force⟩
    cases owner with
    | true => rfl
    | false =>
      let j (a : Bool) : Bool := if h : a = true then m a h else false
      have forced := force j (fun a ha => by cases ha; rfl)
      exact (Bool.noConfusion (show false = true from forced))
  · rintro rfl
    exact ⟨fun _ _ => true, fun j agree => agree true rfl⟩

/-- This ATL formula has no equivalent CTL formula over underlying graphs,
already on the two games above at the state where the light is off. -/
theorem no_ctl_definition : ¬ ∃ f : Formula Unit, ∀ owner : Bool,
    (game owner).Satisfies canSet false ↔ f.Satisfies (game owner).Edge (game owner).label false := by
  rintro ⟨f, same⟩
  have yes := (same true).mp ((canSet_iff true false).mpr rfl)
  rw [← ctl_agrees f] at yes
  exact Bool.noConfusion ((canSet_iff false false).mp ((same false).mpr yes))

end Control
end ATL.CTL
