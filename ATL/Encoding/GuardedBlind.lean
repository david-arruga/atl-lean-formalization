import ATL.Encoding.GuardedNeedle

/-! REP-005. A size convention that omits an unsorted menu cannot
bound positional reads for a self-contained answer. Fix the two
states, signature, guard program, and even the menu length before
choosing the tree. The output type and all processing between
queries are unrestricted. Only the names in the menu vary. -/
namespace ATL.Encoding.Guarded.Sparse.Needle
open Probe
variable {n : Nat}

def Distinct (a : Fin n → Nat) := ∀ i j, a i = a j → i = j

def menu (hn : 0 < n) (a : Fin n → Nat) (h : Distinct a) : Menu where
  names := (List.finRange n).map a
  positive := by simpa
  unique := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp fun {i j} hij e => hij (h i j e)

theorem present (hn : 0 < n) (a : Fin n → Nat) (h : Distinct a) :
    0 ∈ (menu hn a h).names ↔ ∃ i, a i = 0 := by
  simp [menu]

theorem standard (n : Nat) : Distinct (ordinary (n:=n)) := by
  intro i j e
  exact Fin.ext (Nat.succ.inj e)

theorem altered (j : Fin n) : Distinct (changed j) := by
  intro i k e
  simp only [changed] at e
  split at e <;> split at e <;> omega

/-- Only one Boolean observation of the answer is used. -/
theorem observe {Y : Type u} (hn : 0 < n) (t : Tree n Y) (P : Y → Prop)
    (correct : ∀ a h, P (Probe.run t a).1 ↔ 0 ∈ (menu hn a h).names) :
    n ≤ (Probe.run t ordinary).2.length := by
  apply lower
  intro j eq
  have yes := (correct (changed j) (altered j)).mpr
    ((present hn _ _).mpr ⟨j,by simp [changed]⟩)
  rw [← eq] at yes
  obtain ⟨i,hi⟩ := (present hn _ _).mp ((correct ordinary (standard n)).mp yes)
  simp [ordinary] at hi

structure Output where
  State : Type
  game : Model (Fin 1) State (Fin 1)

def Covers (r : Nat) (m : Menu) (y : Output) :=
  ∃ R, (model (rows r m)).AlternatingBisimulation y.game R ∧
    (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t)

theorem invariant {r : Nat} {m : Menu} {y : Output} (c : Covers r m y) :
    (∀ t, y.game.Satisfies test t) ↔ 0 ∈ m.names := by
  obtain ⟨R,b,f,g⟩ := c
  rw [← everywhere r m]
  constructor
  · intro h s
    obtain ⟨t,rel⟩ := f s
    exact (b.satisfies_iff test rel).mpr (h t)
  · intro h t
    obtain ⟨s,rel⟩ := g t
    exact (b.satisfies_iff test rel).mp (h s)

def Correct (r : Nat) (hn : 0 < n) (t : Tree n Output) :=
  ∀ a h, Covers r (menu hn a h) (Probe.run t a).1

theorem read_all (r : Nat) (hn : 0 < n) (t : Tree n Output) (h : Correct r hn t) :
    n ≤ (Probe.run t ordinary).2.length :=
  observe hn t (fun y => ∀ s, y.game.Satisfies test s) fun a u => invariant (h a u)

/-- For every proposed bound and every asymptotic threshold, even
a tree designed specifically for the selected program and length
must exceed the bound on a valid input. -/
theorem no_bound (B : Nat → Nat) (threshold : Nat) :
    ∃ (r n : Nat) (hn : 0 < n),
      let x := exampleGame r (menu hn ordinary (standard n))
      threshold ≤ printed x ∧
      ∀ t, Correct r hn t → B (printed x) < (Probe.run t ordinary).2.length := by
  refine ⟨threshold,B (2*threshold+5)+1,Nat.succ_pos _,?_⟩
  dsimp only
  rw [printed_size]
  exact ⟨by omega,fun t h => read_all _ _ t h⟩

end ATL.Encoding.Guarded.Sparse.Needle
