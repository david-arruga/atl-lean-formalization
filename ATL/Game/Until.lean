import ATL.Semantics

/-!
Strong until with guard P and target T. A compatible path must reach T at
some finite time, and P must hold strictly before that time. The induction
principle below works on arbitrary games. The finite-layer characterization
uses the finiteness of the state space.
-/
namespace ATL.Game

variable {Agent State : Type} (G : ATL.Game Agent State)

/-- The operator in the translation of strong until (AHK 2002, Theorem 6.1). -/
def untilStep (C : Agent → Prop) (P T Y : State → Prop) (s : State) : Prop :=
  T s ∨ (P s ∧ G.cpre C Y s)

/-- The nth layer of guarded reachability, starting from the target at time zero. -/
def untilLayer (C : Agent → Prop) (P T : State → Prop) : Nat → State → Prop
  | 0 => T
  | n + 1 => G.untilStep C P T (untilLayer C P T n)

/-- Truth of strategic strong until, expressed for arbitrary state predicates. -/
def reachUntil (C : Agent → Prop) (P T : State → Prop) (s : State) : Prop :=
  ∃ F : G.Strategy C, ∀ path, G.Outcome C s F path →
    ∃ n, T (path n) ∧ ∀ j < n, P (path j)

/-- Every region closed under the until rule contains every winning state.
Against a fixed candidate strategy we construct a compatible path that stays
outside the region for as long as the guard has held. -/
theorem reachUntil_induction (C : Agent → Prop) (P T Y : State → Prop)
    (closed : ∀ s, G.untilStep C P T Y s → Y s) {s : State}
    (win : G.reachUntil C P T s) : Y s := by
  classical
  apply Classical.byContradiction
  intro outside
  obtain ⟨F, hF⟩ := win
  have reply (xs : List State) (v : State) :
      ∃ t, G.moveOutcome C v (F xs v) t ∧ (¬ Y v → P v → ¬ Y t) := by
    by_cases h : ¬ Y v ∧ P v
    · have escape : ∃ j, G.Compatible C v (F xs v) j ∧ ¬ Y (G.next v j) := by
        apply Classical.byContradiction
        intro none
        apply h.1 (closed v (.inr ⟨h.2, F xs v, ?_⟩))
        intro j hj
        exact Classical.byContradiction (fun hbad => none ⟨j, hj, hbad⟩)
      obtain ⟨j, hj, hout⟩ := escape
      exact ⟨_, ⟨j, hj, rfl⟩, fun _ _ => hout⟩
    · obtain ⟨t, ht⟩ := G.moveOutcome_nonempty C v (F xs v)
      exact ⟨t, ht, fun hy hp => False.elim (h ⟨hy, hp⟩)⟩
  let trace : Nat → List State × State := Nat.rec ([], s) fun _ pair =>
    (pair.1 ++ [pair.2], Classical.choose (reply pair.1 pair.2))
  let path (n : Nat) := (trace n).2
  have hist (n : Nat) : past path n = (trace n).1 := by
    induction n with
    | zero => rfl
    | succ n ih => change past path n ++ [path n] = (trace n).1 ++ [path n]; rw [ih]
  have steps (n : Nat) := Classical.choose_spec (reply (trace n).1 (path n))
  have outcome : G.Outcome C s F path := by
    refine ⟨rfl, fun n => ?_⟩
    rw [hist]
    exact (steps n).1
  obtain ⟨n, target, guards⟩ := hF path outcome
  have avoid (i : Nat) (hi : i ≤ n) : ¬ Y (path i) := by
    induction i with
    | zero => exact outside
    | succ i ih => exact (steps i).2 (ih (by omega)) (guards i (by omega))
  exact avoid n (Nat.le_refl _) (closed _ (.inl target))

private theorem first_layer {L : Nat → Prop} (existsLayer : ∃ n, L n) :
    ∃ n, L n ∧ ∀ k, L k → n ≤ k := by
  classical
  obtain ⟨n, hn⟩ := existsLayer
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ L k
    · obtain ⟨k, hk, hL⟩ := h
      exact ih k hk hL
    · exact ⟨n, hn, fun k hL => Nat.le_of_not_gt (fun hk => h ⟨k, hk, hL⟩)⟩

/-- A single positional strategy wins from every layer. A start in layer n
guarantees a witness time at most n, which can vary across compatible plays. -/
theorem untilLayer_positional (C : Agent → Prop) (P T : State → Prop) :
    ∃ move : (v : State) → G.CoalitionMove C v,
      ∀ n s, G.untilLayer C P T n s → ∀ path, G.Outcome C s (fun _ => move) path →
        ∃ i ≤ n, T (path i) ∧ ∀ j < i, P (path j) := by
  classical
  let L := G.untilLayer C P T
  let available (v : State) := ∃ k, ∃ m : G.CoalitionMove C v,
    ∀ j, G.Compatible C v m j → L k (G.next v j)
  let best (v : State) (h : available v) := Classical.choose (first_layer h)
  let move (v : State) : G.CoalitionMove C v :=
    if h : available v then Classical.choose (Classical.choose_spec (first_layer h)).1
    else fun a _ => Classical.choice (G.actionNonempty v a)
  have decrease {k v} (h : L (k + 1) v) (ht : ¬ T v) {t}
      (step : G.moveOutcome C v (move v) t) : P v ∧ ∃ b, b ≤ k ∧ L b t := by
    obtain ⟨hp, m, hm⟩ := h.resolve_left ht
    have ha : available v := ⟨k, m, hm⟩
    obtain ⟨j, hj, rfl⟩ := step
    refine ⟨hp, best v ha, (Classical.choose_spec (first_layer ha)).2 k ⟨m, hm⟩, ?_⟩
    apply Classical.choose_spec (Classical.choose_spec (first_layer ha)).1 j
    simpa only [move, dif_pos ha] using hj
  refine ⟨move, fun n s hs path hp => ?_⟩
  have descend (k start : Nat) (hk : L k (path start)) :
      ∃ i ≤ k, T (path (start + i)) ∧ ∀ j < i, P (path (start + j)) := by
    induction k using Nat.strongRecOn generalizing start with
    | ind k ih =>
      by_cases ht : T (path start)
      · exact ⟨0, Nat.zero_le _, by simpa using ht, fun j hj => False.elim (by omega)⟩
      cases k with
      | zero => exact False.elim (ht hk)
      | succ k =>
        obtain ⟨guard, b, hb, hnext⟩ := decrease hk ht (hp.2 start)
        obtain ⟨i, hi, hit, before⟩ := ih b (by omega) (start + 1) hnext
        refine ⟨i + 1, by omega, ?_, ?_⟩
        · simpa only [Nat.add_right_comm start 1 i, Nat.add_succ] using hit
        · intro j hj
          cases j with
          | zero => simpa using guard
          | succ j =>
            simpa only [Nat.add_right_comm start 1 j, Nat.add_succ] using before j (by omega)
  simpa using descend n 0 (hp.1.symm ▸ hs)

end ATL.Game
