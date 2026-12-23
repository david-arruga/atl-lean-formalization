import ATL.Encoding.RelationStackValidated

/-! Twenty-lane compilation of the model checker used by validation.
A fault answers false immediately. Completion transfers the deck. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Wire.Pull.Project

variable {R : Type} {α : Type}

def deck (d : RowMachine.Deck α) : SweepLane → α :=
  Sum.elim (pack d.core) (five d.labels d.address d.copy d.field d.result)

def asDeck (f : SweepLane → α) : RowMachine.Deck α :=
  ⟨unpack (fun i => f (.inl i)),f (.inr 0),f (.inr 1),f (.inr 2),f (.inr 3),f (.inr 4)⟩

theorem read_deck (s : RowMachine.Deck Word) :
    asDeck (column (deck s) 0) = RowMachine.read s := by
  have zero (w : Word) : w[0]? = w.head? := by cases w <;> rfl
  change RowMachine.Deck.mk (unpack (column (pack s.core) 0)) s.labels[0]? s.address[0]?
    s.copy[0]? s.field[0]? s.result[0]? = _
  rw [tops,zero,zero,zero,zero,zero]
  rfl

def deckOps (a : RowMachine.Deck Stack.Op) : Plan SweepLane := fun i => (some i,deck a i)

theorem issue_deck (s : RowMachine.Deck Word) (a : RowMachine.Deck Stack.Op) :
    apply (deckOps a) (deck s) = deck (RowMachine.issue s a) :=
  sweep_ext rfl rfl

variable (next : R)

def modelStage : Stage Model.Mode R SweepLane where
  start := .players
  input _ _ := none
  answer p := if p = .fault then some false else none
  rule p v :=
    if p = .done then (.inr next,keepAll) else
      let z := Model.control p (asDeck v)
      (.inl z.1,deckOps z.2)

theorem model_stable (p : Model.Mode) (s : RowMachine.Deck Word) (n : Nat)
    (h : p = .done ∨ p = .fault) : Model.run n (p,s) = (p,s) := by
  induction n with
  | zero => rfl
  | succ n ih => rcases h with rfl|rfl <;> exact ih

theorem model_pass (x : Model.State) (d : Nat)
    (last : (Model.run d x).1 = .done)
    (live : ∀ j, j < d → (Model.run j x).1 ≠ .done) :
    Transfer (modelStage next) x.1 (deck x.2) (d+1) next (deck (Model.run d x).2) := by
  induction d generalizing x with
  | zero =>
    change x.1 = .done at last
    refine Transfer.exit (a := keepAll) ?_ ?_ <;> simp [modelStage,last]
  | succ d ih =>
    have h : x.1 ≠ .done := live 0 (by omega)
    have f : x.1 ≠ .fault := by
      intro e
      rw [model_stable x.1 x.2 _ (.inr e)] at last
      exact h last
    let z := Model.control x.1 (RowMachine.read x.2)
    refine Transfer.more (q := z.1) (a := deckOps z.2) ?_ ?_ ?_
    · simp [modelStage,f]
    · simp [modelStage,h,read_deck,z]
    · rw [issue_deck]
      exact ih (Model.step x) last (fun j lt => live (j+1) (by omega))

theorem model_fail (x : Model.State) (d : Nat) (last : (Model.run d x).1 = .fault) :
    ∃ t ≤ d, Reject (modelStage next) x.1 (deck x.2) t := by
  induction d generalizing x with
  | zero =>
    change x.1 = .fault at last
    exact ⟨0,by omega,.stop (by simp [modelStage,last])⟩
  | succ d ih =>
    by_cases f : x.1 = .fault
    · exact ⟨0,by omega,.stop (by simp [modelStage,f])⟩
    have h : x.1 ≠ .done := by
      intro e
      rw [model_stable x.1 x.2 _ (.inl e)] at last
      exact f last
    obtain ⟨t,le,g⟩ := ih (Model.step x) last
    let z := Model.control x.1 (RowMachine.read x.2)
    refine ⟨t+1,by omega,Reject.more (q := z.1) (a := deckOps z.2) ?_ ?_ ?_⟩
    · simp [modelStage,f]
    · simp [modelStage,h,read_deck,z]
    · rw [issue_deck]
      exact g

variable (x : Source)

theorem valid_model (ok : x.Valid) :
    Transfer (modelStage next) .players (deck (Model.boot (Model.source x)).2)
      (Model.time x+1) next (deck (Model.final x [] .done).2) := by
  obtain ⟨eq,h⟩ := Model.first x ok []
  rw [List.append_nil] at eq h
  have g := model_pass next (Model.boot (Model.source x)) (Model.time x)
    (by rw [eq]; rfl) (fun j lt e => Nat.not_le_of_gt lt ((h j).mp e))
  rw [eq] at g
  exact g

theorem invalid_model (bad : ¬ x.Valid) :
    ∃ t ≤ Model.time x,
      Reject (modelStage next) .players (deck (Model.boot (Model.source x)).2) t := by
  have g := Model.invalid x bad []
  rw [List.append_nil] at g
  exact model_fail next _ _ g

end ATL.Encoding.Listed.Relation.StackSweep
