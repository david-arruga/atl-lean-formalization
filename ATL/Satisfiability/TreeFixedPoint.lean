import ATL.Satisfiability.TreeCodes
import ATL.Satisfiability.HintikkaStability

/-! Solve the pair game with two bounded iterations. Only the generic
finite chain lemmas from HintikkaStability are used. Invalid codes and
duplicates cannot make the bound too small. -/
namespace ATL.AlternatingTree.Machine
open Hintikka.Tableau
variable {L Q : Type} {d : Nat} (M : Machine L Q d)
abbrev Vertex := {p // M.valid p}
def cap := 3 ^ M.states.length

theorem finite : ∃ l : List M.Vertex, l.length ≤ M.cap ∧ ∀ x, x ∈ l := by
  classical
  let select (x : Cell Q) : Option M.Vertex :=
    if h : M.valid x.view then some ⟨x.view,h⟩ else none
  refine ⟨(Cell.codes M.states).filterMap select,?_,?_⟩
  · rw [cap,← Cell.count]
    exact List.length_filterMap_le ..
  · rintro ⟨p,h⟩
    obtain ⟨c,m,rfl⟩ := Cell.complete M.states p h.1 (fun _ z => (h.2 _ z).1)
    exact List.mem_filterMap.mpr ⟨c,m,by simp [select,h]⟩

theorem phase_change (A : Pair Q → Prop) (i j : Nat)
    (eq : ∀ p, M.valid p → M.phase A i p → M.phase A j p)
    (p : Pair Q) (h : M.phase A (i+1) p) : M.phase A (j+1) p := by
  obtain ⟨a,R,l,g⟩ := h
  exact ⟨a,R,l,fun u => ⟨(g u).1,(g u).2.imp_right (eq _ (M.child_valid l u))⟩⟩

theorem phase_bound (A : Pair Q → Prop) {p : Pair Q} (v : M.valid p) :
    (∃ i, M.phase A i p) ↔ M.phase A M.cap p := by
  obtain ⟨l,b,m⟩ := M.finite
  let R (i : Nat) (x : M.Vertex) := M.phase A i x.val
  have next (i j : Nat) (e : R i = R j) : R (i+1) = R (j+1) := by
    funext x
    apply propext
    exact ⟨M.phase_change A i j (fun p h => (Iff.of_eq (congrFun e ⟨p,h⟩)).mp) _,
      M.phase_change A j i (fun p h => (Iff.of_eq (congrFun e ⟨p,h⟩)).mpr) _⟩
  exact Rounds.bounded l m R next (fun i x => M.phase_up A i x.val) _ b ⟨p,v⟩

def shrink (A : Pair Q → Prop) : Pair Q → Prop :=
  fun p => A p ∧ M.phase A M.cap p

def outer := Rounds.iter M.shrink M.valid

theorem outer_valid (i : Nat) (p : Pair Q) : M.outer i p → M.valid p := by
  induction i with
  | zero => exact id
  | succ i ih => exact fun a => ih a.1

theorem fixed : M.outer M.cap = M.shrink (M.outer M.cap) := by
  obtain ⟨l,b,m⟩ := M.finite
  let R (i : Nat) (x : M.Vertex) := M.outer i x.val
  have full (i j : Nat) (e : R i = R j) : M.outer i = M.outer j := by
    funext p
    apply propext
    exact ⟨fun h => (Iff.of_eq (congrFun e ⟨p,M.outer_valid i p h⟩)).mp h,
      fun h => (Iff.of_eq (congrFun e ⟨p,M.outer_valid j p h⟩)).mpr h⟩
  have next (i j : Nat) (e : R i = R j) : R (i+1) = R (j+1) :=
    congrArg (fun A x => M.shrink A (Subtype.val x)) (full i j e)
  exact full _ _ (Rounds.stable l m R next (fun _ _ h => h.1) M.cap b)

theorem greatest {A : Pair Q → Prop} (h : M.refuge A) (i : Nat) :
    ∀ p, A p → M.outer i p := by
  induction i with
  | zero => exact fun p a => (h p a).1
  | succ i ih =>
    intro p a
    have b := h p a
    exact ⟨ih p a,M.phase_mono ih _ p ((M.phase_bound A b.1).mp b.2)⟩

theorem solved : M.refuge (M.outer M.cap) := by
  intro p h
  have a : M.shrink (M.outer M.cap) p := by rw [← M.fixed]; exact h
  exact ⟨M.outer_valid _ _ h,M.cap,a.2⟩

theorem decision : M.outer M.cap M.init ↔ ∃ V, M.Accepts V := by
  rw [nonempty_iff]
  exact ⟨fun h => ⟨_,M.solved,h⟩,fun ⟨_,a,b⟩ => M.greatest a _ _ b⟩

end ATL.AlternatingTree.Machine
