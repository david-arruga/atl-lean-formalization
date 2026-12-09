import ATL.Completeness.FiniteTree

/-! Strategies on the full tree of joint profiles. A strategy reads the
finite profile history since the starting node. Distinct profiles are
distinct children, so that history can be read from visited addresses. -/
namespace ATL.InfinitePlay
open LabelledTree
variable {J : Type}

def prefixOf (play : Nat → J) : Nat → List J
  | 0 => []
  | i + 1 => play 0 :: prefixOf (fun k => play (k + 1)) i

def visit (a : List J) (hist : List J) := hist.reverse ++ a

def node (a : List J) (play : Nat → J) (i : Nat) := visit a (prefixOf play i)

theorem node_tail (a : List J) (play : Nat → J) (i : Nat) :
    node a play (i + 1) = node (play 0 :: a) (fun k => play (k + 1)) i := by
  simp [node, visit, prefixOf]

theorem node_succ (a : List J) (play : Nat → J) (i : Nat) :
    node a play (i + 1) = play i :: node a play i := by
  induction i generalizing a play with
  | zero => rfl
  | succ i ih => rw [node_tail, ih, node_tail a play i]

abbrev Policy (C : Control J) := List J → C.Choice

def Compatible (C : Control J) (F : Policy C) (play : Nat → J) :=
  ∀ i, C.allows (F (prefixOf play i)) (play i)

def Wins (C : Control J) (a : List J) (P : (Nat → List J) → Prop) :=
  ∃ F : Policy C, ∀ play, Compatible C F play → P (node a play)

def Until (guard goal : List J → Prop) (path : Nat → List J) :=
  ∃ i, goal (path i) ∧ ∀ j < i, guard (path j)

theorem until_now (C : Control J) {a : List J} {P Q : List J → Prop} (hq : Q a) :
    Wins C a (Until P Q) :=
  ⟨fun _ => Classical.choice C.inhabited, fun _ _ => ⟨0, hq, by simp⟩⟩

theorem until_step (C : Control J) {a : List J} {P Q : List J → Prop} (hp : P a)
    (advance : ∃ c, ∀ j, C.allows c j → Wins C (j :: a) (Until P Q)) :
    Wins C a (Until P Q) := by
  classical
  obtain ⟨c, hc⟩ := advance
  let F : Policy C
    | [] => c
    | j :: hist => if h : C.allows c j then (hc j h).choose hist else Classical.choice C.inhabited
  refine ⟨F, fun play allowed => ?_⟩
  have hj : C.allows c (play 0) := allowed 0
  have tail : Compatible C (hc _ hj).choose (fun i => play (i + 1)) := by
    intro i
    simpa [F, prefixOf, hj] using allowed (i + 1)
  obtain ⟨i, hit, earlier⟩ := (hc _ hj).choose_spec _ tail
  refine ⟨i+1, (node_tail ..) ▸ hit, ?_⟩
  intro j hj'
  cases j with
  | zero => exact hp
  | succ j => rw [node_tail]; exact earlier j (by omega)

/-- Follow a locally chosen move while an invariant is pending. It can stop
propagating only after a release label, and safety also holds at release. -/
theorem invariant (C : Control J) {active safe release : List J → Prop}
    (step : ∀ a, active a → safe a ∧
      (release a ∨ ∃ c, ∀ j, C.allows c j → active (j :: a))) {a} (start : active a) :
    Wins C a (fun path => ∀ i, (∀ j < i, ¬ release (path j)) → safe (path i)) := by
  classical
  let choose (s : List J) := if h : ∃ c, ∀ j, C.allows c j → active (j :: s)
    then h.choose else Classical.choice C.inhabited
  refine ⟨fun hist => choose (visit a hist), fun play allowed => ?_⟩
  have persist (i) (no : ∀ j < i, ¬ release (node a play j)) : active (node a play i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have here := ih (fun j hj => no j (by omega))
      have h := ((step _ here).2).resolve_left (no i (by omega))
      rw [node_succ]
      apply h.choose_spec
      have works : C.allows (choose (node a play i)) (play i) := allowed i
      simpa only [choose, dif_pos h] using works
  exact fun i no => (step _ (persist i no)).1

end ATL.InfinitePlay
