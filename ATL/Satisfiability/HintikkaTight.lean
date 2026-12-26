import ATL.Satisfiability.HintikkaGrand
import ATL.Satisfiability.Tight

/-! Compare the prepared variant to the project's exact-support interface.
The positive player guard is essential when no player name occurs.
The algorithmic comparison is a corollary of both semantic proofs. -/
namespace ATL.Hintikka.Tableau.Prepare
open Form Board
variable {n : Nat} {P : Type}

theorem source_support (g : Formula (Fin n) P) (i : Fin n) :
    (core (source g)).support i ↔ g.support i := by
  induction g <;> simp [source,core,Formula.imp,Formula.support, *]

theorem pivot_support (f : F n P) (i : Fin n) :
    ∀ a ∈ pivots f, (core a).support i → (core f).support i := by
  induction f <;> simp only [pivots,core,Formula.imp,Formula.support,List.mem_append,
    List.mem_cons,List.not_mem_nil] <;> grind [core]

theorem test_support (p : P) (l : Fs n P) (i : Fin n) :
    (core (test p l)).support i → ∃ a ∈ l, (core a).support i := by
  induction l with
  | nil => simp [test,top,core,Formula.imp,Formula.support]
  | cons a l ih =>
    simp only [test,conj,core,Formula.imp,Formula.support,List.mem_cons]
    grind

theorem input_support (p : P) (f : F n P) (i : Fin n) :
    (core (input p f)).support i ↔ (core f).support i := by
  simp only [input,conj,guard,core,Formula.imp,Formula.support,false_or]
  refine ⟨?_,Or.inl⟩
  rintro (a|a)
  · exact a
  obtain ⟨b,h,m⟩ := test_support _ _ _ a
  exact pivot_support f i b h m

variable {k : Nat} {p : Fin k} {g : InputFormula n k}
abbrev TightOrders (g : InputFormula n k) (p : Fin k) :=
  Orders (input p (source g.compact.decode)) p

variable {O : TightOrders g p} {l : List (Event g.namedPlayers.length (Fin k))}

theorem tight (a : O.Agenda l) :
    (0 < g.namedPlayers.length ∧ O.IsOpen l) ↔ g.decode.TightSatisfiable := by
  rw [← g.compact_iff,project a]
  constructor
  · rintro ⟨pos,T,M,s,h⟩
    exact finiteSatisfiable_of_satisfies pos p M h
  · rintro ⟨q,M,s,h⟩
    exact ⟨M.players_pos,_,M.toModel,s,h⟩

theorem agreement (a : O.Agenda l) :
    (0 < g.namedPlayers.length ∧ O.IsOpen l) ↔ g.checkTight = true :=
  (tight a).trans g.checkTight_correct.symm

theorem tight_instance (g : InputFormula n k) (p : Fin k) :
    ∃ (R : TightOrders g p) (jobs : List (Event g.namedPlayers.length (Fin k))),
      R.Agenda jobs ∧ ((0 < g.namedPlayers.length ∧ R.IsOpen jobs) ↔ g.decode.TightSatisfiable) := by
  obtain ⟨R⟩ := orders_exist (input p (source g.compact.decode)) p
  obtain ⟨jobs,a,_⟩ := R.agenda_exists
  exact ⟨R,jobs,a,tight a⟩

end ATL.Hintikka.Tableau.Prepare
