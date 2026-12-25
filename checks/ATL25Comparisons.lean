import ATL.Model.FiniteEvaluation
import ATL.Satisfiability.TreeAlphabet

/-! Independent end-to-end checks for the three semantic comparisons.
These statements use only the public endpoints. -/
namespace ATL.Tests.ATL25
open Model.Moore TreeAutomaton FiniteClock FinalTree
variable {n k p : Nat} {Atom A : Type}

/-- Both roles on one input tree, with the same letter for every copy. -/
theorem game_language (hk : 0 < k) (V : Tree n k p) (f : Form n p) :
    ((machine k false f).Accepts V ↔ VerifierWins (game hk V) f []) ∧
    ((machine k true f).Accepts V ↔ FalsifierWins (game hk V) f []) := by
  have eq (b : Bool) : (machine k b f).Accepts V ↔ holds hk V [] b f :=
    Iff.trans ⟨run_of_machine, machine_of_run⟩ (accepts_iff hk V b f)
  rw [eq, eq, verifier_iff_region, falsifier_iff_not_region,
    region_eq_satisfies _ (finite_image hk V)]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- At the sufficient degree the projected machine detects the existence of
a Moore product witness even over an infinite ambient atom type. -/
theorem moore_language (players : 0 < n) (f : Formula (Fin n) Atom) :
    MooreSat players f ↔
      ∃ V, (machine (uniformMoves n f.nodeCount) false (numbered f)).Accepts V :=
  (concurrent_iff_moore players f).symm.trans (projected_nonempty players f)

/-- A finitely bounded evaluation game can be used without dropping unused agents.
The original model need not itself have a finite set of successors. -/
theorem moore_game (players : 0 < n) (f : Form n p) :
    MooreSat players f ↔ ∃ V : Tree n (uniformMoves n f.nodeCount) p,
      VerifierWins (game (uniformMoves_pos n f.nodeCount) V) f [] :=
  (concurrent_iff_moore players f).symm.trans ((satisfiable players f).trans
    (exists_congr fun V => (game_language (uniformMoves_pos n f.nodeCount) V f).1))

/-- Any extra players are fixed before the automaton. No additional
name is inferred from the temporal annotations. -/
theorem general_language (g : Formula A Atom) :
    GeneralMooreSat g ↔ ∃ (m : Nat) (_ : 0 < m) (i : A → Fin m),
      g.Faithful i ∧ ∃ V, (machine (uniformMoves m (g.renamePlayers i).nodeCount)
        false (numbered (g.renamePlayers i))).Accepts V := by
  simp only [GeneralMooreSat, moore_language]

#print axioms game_language
#print axioms moore_language
#print axioms moore_game
#print axioms general_language
end ATL.Tests.ATL25
