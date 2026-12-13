import ATL.Model.FiniteCheck

/-! A test of separate strategic safety witnesses in the ordinary path
semantics (compare LSZ14, Lemma 2(7)). -/
namespace ATL.Examples.SafetyWitnesses

/-- State 0 offers a choice between two absorbing states. The first atom
holds at 0 and 1, the second only at 0. -/
def table : FiniteCGS 1 3 2 where
  players_pos := by decide
  moveCount _ _ := 2
  moves_pos _ _ := by decide
  transition s j := if s = 0 then (if j 0 = 0 then 1 else 2) else s
  label s a := s = 0 ∨ (s = 1 ∧ a = 0)

abbrev player : Fin 1 → Prop := fun _ => True
abbrev p : Formula (Fin 1) (Fin 2) := .atom 0
abbrev q : Formula (Fin 1) (Fin 2) := .atom 1

private abbrev labels : ∀ s, DecidablePred (table.label s) :=
  fun s a => inferInstanceAs (Decidable (s = 0 ∨ (s = 1 ∧ a = 0)))

private abbrev members : DecidablePred player := fun _ => isTrue trivial

/-- Going to 2 keeps the implication true. Going to 1 keeps p true.
Both successors falsify q. These are three semantic statements, obtained
by applying correctness of the verified finite evaluator. -/
theorem separate_safety :
    table.toModel.Satisfies (.always player (.imp p q)) 0 ∧
    table.toModel.Satisfies (.always player p) 0 ∧
    ¬ table.toModel.Satisfies (.always player q) 0 := by
  rw [← table.check_correct labels (.always player (.imp p q)) (members, (), ()),
      ← table.check_correct labels (.always player p) (members, ()),
      ← table.check_correct labels (.always player q) (members, ())]
  decide

end ATL.Examples.SafetyWitnesses
