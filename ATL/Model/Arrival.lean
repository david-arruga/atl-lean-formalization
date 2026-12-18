import ATL.Model.IndexedATS
import ATL.Model.HennessyMilner
import ATL.Model.FiniteMoveArena

/-! CGS to indexed ATS, adapting LMO08, Theorem 4.2(3), p. 20.
A start copy covers a state even if it has no incoming transition.
Arrival records retain the source and the whole legal profile. -/
namespace ATL.Model
variable {Agent S Atom : Type} (M : Model Agent S Atom)

inductive Copy where
  | start (s : S)
  | hit (s : S) (j : (a : Agent) → M.Action s a)

def project : M.Copy → S
  | .start s => s
  | .hit s j => M.next s j

def cell (s : S) (a : Agent) (i : M.Action s a) (u : M.Copy) : Prop :=
  ∃ j : (b : Agent) → M.Action s b, j a = i ∧ Copy.hit s j = u

theorem cell_nonempty (s : S) (a : Agent) (i : M.Action s a) :
    ∃ u, M.cell s a i u := by
  classical
  let j : (b : Agent) → M.Action s b :=
    fun b => if h : a = b then h ▸ i else Classical.choice (M.actionNonempty s b)
  exact ⟨.hit s j, j, by simp [j], rfl⟩

theorem cell_unique {s : S} {a : Agent} {i k : M.Action s a} {u : M.Copy}
    (hi : M.cell s a i u) (hk : M.cell s a k u) : i = k := by
  obtain ⟨j, rfl, rfl⟩ := hi
  obtain ⟨m, rfl, h⟩ := hk
  cases h
  rfl

variable [Nonempty Agent]

theorem cell_intersection (s : S) (j : (a : Agent) → M.Action s a) (u : M.Copy) :
    (∀ a, M.cell s a (j a) u) ↔ u = Copy.hit s j := by
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty Agent›
    obtain ⟨m, _, rfl⟩ := h a
    have eq : m = j := funext fun b => M.cell_unique ⟨m, rfl, rfl⟩ (h b)
    rw [eq]
  · rintro rfl a
    exact ⟨j, rfl, rfl⟩

def arrival : IndexedATS Agent M.Copy Atom where
  Choice u := M.Action (M.project u)
  available u := M.actionNonempty (M.project u)
  allows u := M.cell (M.project u)
  resolve u j := .hit (M.project u) j
  singleton u := M.cell_intersection (M.project u)
  label u := M.label (M.project u)

theorem arrival_bisimulation :
    M.AlternatingBisimulation M.arrival.toModel (fun s u => s = M.project u) where
  atoms {_ _} h _ := by cases h; rfl
  forth := by
    intro s u h C m
    subst s
    refine ⟨m, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  back := by
    intro u s h C m
    subst s
    refine ⟨m, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩

theorem arrival_cover :
    ∃ R, M.AlternatingBisimulation M.arrival.toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) :=
  ⟨_, M.arrival_bisimulation, fun s => ⟨.start s, rfl⟩, fun u => ⟨M.project u, rfl⟩⟩

theorem arrival_truth (f : Formula Agent Atom) (u : M.Copy) :
    M.Satisfies f (M.project u) ↔ M.arrival.toModel.Satisfies f u :=
  M.arrival_bisimulation.satisfies_iff f (s := M.project u) (t := u) rfl

end ATL.Model

namespace ATL.FiniteCGS
variable {k q p : Nat} (G : FiniteCGS k q p)

/-- One start for each source state and one hit per entry of its table. -/
def copies : List G.toModel.Copy :=
  (List.finRange q).map Model.Copy.start ++
    (List.finRange q).flatMap fun s => (G.jointProfiles s).map fun (j : (a : Fin k) → Fin (G.moveCount s a)) =>
      Model.Copy.hit s j

theorem mem_copies (u : G.toModel.Copy) : u ∈ G.copies := by
  cases u with
  | start s => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))
  | hit s j =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨s, List.mem_finRange s, List.mem_map.mpr ⟨j, G.mem_jointProfiles s j, rfl⟩⟩))

theorem length_copies : G.copies.length = q + G.transitionCount := by
  unfold copies transitionCount
  rw [List.length_append, List.length_map, List.length_finRange]
  congr 1
  generalize List.finRange q = states
  induction states with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, G.length_jointProfiles]
    rfl

theorem finite_arrival :
    ∃ (P : IndexedATS (Fin k) G.toModel.Copy (Fin p)) (R : Fin q → G.toModel.Copy → Prop),
      G.toModel.AlternatingBisimulation P.toModel R ∧
      (∀ s, ∃ u ∈ G.copies, R s u) ∧ (∀ u, ∃ s, R s u) ∧
      P.toModel.ImageFinite := by
  letI : Nonempty (Fin k) := ⟨⟨0, G.players_pos⟩⟩
  obtain ⟨R, b, allS, allU⟩ := G.toModel.arrival_cover
  refine ⟨G.toModel.arrival, R, b, ?_, allU, fun _ => ⟨G.copies, fun _ => G.mem_copies _⟩⟩
  intro s
  obtain ⟨u, h⟩ := allS s
  exact ⟨u, G.mem_copies u, h⟩

end ATL.FiniteCGS
