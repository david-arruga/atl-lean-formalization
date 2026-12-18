import ATL.Model.Effectivity

/-! GJT13 Proposition 4. On Nat an infinite set is unbounded, and a
cofinite set contains a tail. Both tests are stated directly with bounds. -/
namespace ATL.CofinitePower

def Tail (X : Nat → Prop) := ∃ n, ∀ t, n ≤ t → X t
def Unbounded (X : Nat → Prop) := ∀ n, ∃ t, n ≤ t ∧ X t

def power : Effectivity Unit Nat :=
  fun A X => (A () → Unbounded X) ∧ (¬ A () → Tail X)

theorem playable : power.Playable where
  mono sub h := by
    constructor
    · intro a n
      obtain ⟨t, le, ht⟩ := h.1 a n
      exact ⟨t, le, sub t ht⟩
    · intro a
      obtain ⟨n, hn⟩ := h.2 a
      exact ⟨n, fun t le => sub t (hn t le)⟩
  maximal X h := by
    refine ⟨fun _ n => ?_, fun no => (no trivial).elim⟩
    apply Classical.byContradiction
    intro none
    exact h ⟨False.elim, fun _ => ⟨n, fun t le hit => none ⟨t, le, hit⟩⟩⟩
  live A h := by
    by_cases ha : A ()
    · obtain ⟨_, _, bad⟩ := h.1 ha 0
      exact bad
    · obtain ⟨n, hn⟩ := h.2 ha
      exact hn n (Nat.le_refl n)
  safe _ := ⟨fun _ n => ⟨n, Nat.le_refl n, trivial⟩, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  combine disjoint x y := by
    constructor
    · rintro (a | b) n
      · obtain ⟨m, hm⟩ := y.2 (disjoint () a)
        obtain ⟨t, le, ht⟩ := x.1 a (max n m)
        exact ⟨t, Nat.le_trans (Nat.le_max_left ..) le, ht, hm t (Nat.le_trans (Nat.le_max_right ..) le)⟩
      · obtain ⟨m, hm⟩ := x.2 (fun a => disjoint () a b)
        obtain ⟨t, le, ht⟩ := y.1 b (max n m)
        exact ⟨t, Nat.le_trans (Nat.le_max_left ..) le, hm t (Nat.le_trans (Nat.le_max_right ..) le), ht⟩
    · intro neither
      obtain ⟨n, hn⟩ := x.2 (fun a => neither (.inl a))
      obtain ⟨m, hm⟩ := y.2 (fun b => neither (.inr b))
      exact ⟨max n m, fun t le => ⟨hn t (Nat.le_trans (Nat.le_max_left ..) le),
        hm t (Nat.le_trans (Nat.le_max_right ..) le)⟩⟩

theorem not_truly : ¬ power.TrulyPlayable := by
  intro ht
  obtain ⟨t, _, single⟩ := (Effectivity.truly_iff_crown playable).mp ht _ (playable.safe _)
  obtain ⟨u, le, rfl⟩ := single.1 trivial (t + 1)
  exact Nat.not_succ_le_self _ le

theorem no_game (G : Game Unit Nat) (s : Nat) : G.powers s ≠ power :=
  fun eq => not_truly (eq ▸ G.trulyPlayable s)

end ATL.CofinitePower
