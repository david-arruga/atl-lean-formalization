import ATL.Model.FinitePredecessor
import ATL.Game.MoveArena
import ATL.CTL.Embedding

/-! Linear size in AHK §5.1, counting full profiles even when their successors coincide. -/
namespace ATL.FiniteCGS
open Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p)

/-- A state together with one row of its local transition table. -/
abbrev TableRow := (s : Fin q) × ((a : Fin k) → Fin (S.moveCount s a))

def transitionCount := ((List.finRange q).map fun s => actionProduct (S.moveCount s)).sum

private def rows : List S.TableRow :=
  (List.finRange q).flatMap fun s => (S.jointProfiles s).map fun j => ⟨s, j⟩

private theorem rows_cover (r : S.TableRow) : r ∈ S.rows := by
  obtain ⟨s, j⟩ := r
  exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_map.mpr ⟨j, S.mem_jointProfiles s j, rfl⟩⟩

private theorem rows_length : S.rows.length = S.transitionCount := by
  unfold rows transitionCount
  generalize List.finRange q = states
  induction states with
  | nil => rfl
  | cons s rest ih => simp [ih, length_jointProfiles]

variable (A : Fin k → Prop)
private abbrev Vertex := Node S.toModel.toGame A

private def proposal (r : S.TableRow) : S.Vertex A :=
  .pending r.1 (fun a _ => r.2 a)

private def firstEdge (r : S.TableRow) : S.Vertex A × S.Vertex A :=
  (.original r.1, S.proposal A r)

private def secondEdge (r : S.TableRow) : S.Vertex A × S.Vertex A :=
  (S.proposal A r, .original (S.transition r.1 r.2))

/-- Each row supplies the two successive edges of its round. Repetitions
represent shared proposals and shared compatible successors. -/
def arenaEdgeList : List (Node S.toModel.toGame A × Node S.toModel.toGame A) :=
  S.rows.map (S.firstEdge A) ++ S.rows.map (S.secondEdge A)

theorem arenaEdgeList_length : (S.arenaEdgeList A).length = 2 * S.transitionCount := by
  simp [arenaEdgeList, rows_length, Nat.two_mul]

theorem mem_arenaEdgeList (x y : Node S.toModel.toGame A) :
    (x,y) ∈ S.arenaEdgeList A ↔ (arena S.toModel.toGame A).Edge x y := by
  simp only [arenaEdgeList, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨⟨s,j⟩, _, eq⟩ | ⟨⟨s,j⟩, _, eq⟩)
    · cases eq
      exact ⟨(fun | false => (fun a _ => j a) | true => ()), rfl⟩
    · cases eq
      exact ⟨(fun | false => () | true => ⟨_, j, (fun _ _ => rfl), rfl⟩), rfl⟩
  · rintro ⟨profile, rfl⟩
    cases x with
    | original s =>
      let m := profile false
      obtain ⟨j, agree⟩ := S.toModel.exists_completion A s m
      have eq : (fun a (_ : A a) => j a) = m := funext fun a => funext (agree a)
      exact Or.inl ⟨⟨s,j⟩, S.rows_cover _, by simp only [firstEdge, proposal, eq]; rfl⟩
    | pending s m =>
      obtain ⟨j, agree, step⟩ := (profile true).property
      have eq : (fun a (_ : A a) => j a) = m := funext fun a => funext (agree a)
      exact Or.inr ⟨⟨s,j⟩, S.rows_cover _, by
        change (Node.pending s (fun a _ => j a), Node.original (S.toModel.next s j)) = _
        rw [eq, step]
        rfl⟩

private theorem distinct_cover {α : Type} (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[], .nil, Nat.le_refl _, fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, distinct, size, mem⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys, distinct, Nat.le_trans size (Nat.le_succ _), fun x => ?_⟩
      rw [List.mem_cons]
      exact ⟨fun hx => Or.inr ((mem x).mp hx), fun hx => hx.elim (fun eq => eq ▸ h) (mem x).mpr⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨h, distinct⟩, Nat.succ_le_succ size, fun x => by
        simp only [List.mem_cons, mem]⟩

/-- Duplicate-free enumerations of exactly the arena vertices and edges.
Each has at most twice the number of entries of the original CGS table. -/
theorem moveArena_size :
    ∃ (vs : List (Node S.toModel.toGame A)) (es : List (Node S.toModel.toGame A × Node S.toModel.toGame A)),
      vs.Nodup ∧ es.Nodup ∧ (∀ x, x ∈ vs) ∧
      (∀ x y, (x,y) ∈ es ↔ (arena S.toModel.toGame A).Edge x y) ∧
      vs.length ≤ 2 * S.transitionCount ∧ es.length ≤ 2 * S.transitionCount := by
  let edges := S.arenaEdgeList A
  obtain ⟨es, ed, el, em⟩ := distinct_cover edges
  obtain ⟨vs, vd, vl, vm⟩ := distinct_cover (edges.map Prod.fst)
  refine ⟨vs, es, vd, ed, ?_, fun x y => (em (x,y)).trans (S.mem_arenaEdgeList A x y), ?_, ?_⟩
  · intro x
    let B := arena S.toModel.toGame A
    let j (a : Bool) := Classical.choice (B.actionNonempty x a)
    let y := B.next x j
    exact (vm x).mpr (List.mem_map.mpr ⟨(x,y), (S.mem_arenaEdgeList A x y).mpr ⟨j,rfl⟩, rfl⟩)
  · simpa only [edges, List.length_map, arenaEdgeList_length] using vl
  · simpa only [edges, arenaEdgeList_length] using el

end ATL.FiniteCGS
