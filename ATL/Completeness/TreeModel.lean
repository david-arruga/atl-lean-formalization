import ATL.Completeness.GlobalRealization

/-! The concurrent game induced by the final labelled tree. At a fixed
start address, a visited address records every subsequent joint profile.
Strategies on profile histories therefore have the expected AHK meaning. -/
namespace ATL.FinalTree
open NormalForm NormalForm.ExtendedClosure LabelledTree InfinitePlay
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}

noncomputable def model (initial : Gamma p x) : Model (Fin n) (Address x) Atom where
  Action _ _ := Fin (moveBound x)
  actionNonempty _ _ := ⟨⟨0, hk x⟩⟩
  next a j := j :: a
  label a q := Has initial (.atom false q) a

private theorem prefix_length {J : Type} (play : Nat → J) (i : Nat) :
    (prefixOf play i).length = i := by
  induction i generalizing play with
  | zero => rfl
  | succ i ih => simp [prefixOf, ih]

private theorem prefix_snoc {J : Type} (play : Nat → J) (i : Nat) :
    prefixOf play (i+1) = prefixOf play i ++ [play i] := by
  induction i generalizing play with
  | zero => rfl
  | succ i ih => exact congrArg (play 0 :: ·) (ih (fun t => play (t+1)))

private theorem past_length {S : Type} (path : Nat → S) (i : Nat) : (Game.past path i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Game.past, ih]

private theorem recover (a : Address x) (play : Nat → Joint x) (i : Nat) :
    ((node a play i).take i).reverse = prefixOf play i := by
  have eq : (prefixOf play i).reverse.length = i := by simp [prefix_length]
  change (((prefixOf play i).reverse ++ a).take i).reverse = _
  rw [List.take_left' eq, List.reverse_reverse]

/-- A winning profile-history strategy gives a strategy in the game's
existing state-history semantics for every (even non-temporal) objective. -/
theorem enforces_of_wins (initial : Gamma p x) (A : Fin n → Prop) (a : Address x)
    (P : (Nat → Address x) → Prop) (win : Wins (coalition (hk x) A) a P) :
    (model initial).Enforces A a P := by
  obtain ⟨F, wins⟩ := win
  let S : (model initial).toGame.Strategy A := fun hist s => F ((s.take hist.length).reverse)
  refine ⟨S, fun path out => ?_⟩
  let play (i : Nat) : Joint x := (out.2 i).choose
  have sub (i : Nat) : play i :: path i = path (i+1) := (out.2 i).choose_spec.2
  have eq : ∀ i, path i = node a play i := by
    intro i
    induction i with
    | zero => exact out.1
    | succ i ih => rw [node_succ, ← sub, ih]
  have allowed : InfinitePlay.Compatible (coalition (hk x) A) F play := by
    intro i
    have h := (out.2 i).choose_spec.1
    change ∀ b hb, play i b = F (((path i).take (Game.past path i).length).reverse) b hb at h
    change ∀ b hb, play i b = F (prefixOf play i) b hb
    simpa only [past_length, eq, recover] using h
  exact (funext eq) ▸ wins play allowed

/-- A co-strategy enforcing P can answer every state-history strategy of
the original coalition with an actual infinite outcome satisfying P. -/
theorem outcome_of_response (initial : Gamma p x) (A : Fin n → Prop) (a : Address x)
    (P : (Nat → Address x) → Prop) (win : Wins (response (hk x) A) a P)
    (S : (model initial).toGame.Strategy A) :
    ∃ path, (model initial).Outcome A a S path ∧ P path := by
  obtain ⟨F, wins⟩ := win
  let trace : Nat → (List (Joint x) × List (Address x) × Address x) :=
    Nat.rec ([], [], a) fun _ q =>
      let j : Joint x := (F q.1 (S q.2.1 q.2.2)).val
      (q.1 ++ [j], q.2.1 ++ [q.2.2], j :: q.2.2)
  let path i := (trace i).2.2
  let m i := S (trace i).2.1 (path i)
  let play i : Joint x := (F (trace i).1 (m i)).val
  have profiles i : prefixOf play i = (trace i).1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [prefix_snoc, ih]
  have history i : Game.past path i = (trace i).2.1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Game.past, ih]; rfl
  have eq : ∀ i, node a play i = path i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [node_succ, ih]
  have allowed : InfinitePlay.Compatible (response (hk x) A) F play :=
    fun i => ⟨m i, by rw [profiles]⟩
  refine ⟨path, ⟨rfl, fun i => ?_⟩, (funext eq) ▸ wins play allowed⟩
  rw [history]
  exact ⟨play i, (F (trace i).1 (m i)).property, rfl⟩

end ATL.FinalTree
