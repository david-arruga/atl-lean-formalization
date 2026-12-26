import ATL.Satisfiability.HintikkaStability
import ATL.Satisfiability.HintikkaBridge

/-! Fix one legal order for each generated label before redirecting PR.
Only labels reached with those orders are in the initial tableau. -/
namespace ATL.Hintikka.Tableau
open Form Board
variable {n : Nat} {P : Type} {f : F n P} {p : P}

abbrev Node (f : F n P) (p : P) := {D // Generated f p D}
abbrev Orders (f : F n P) (p : P) := (s : Node f p) → Order s.val
abbrev PoolOf (f : F n P) (p : P) := Node f p → Prop

theorem orders_exist (f : F n P) (p : P) : Nonempty (Orders f p) :=
  ⟨fun s => (has_order s.property).choose⟩

def capacity (f : F n P) := 2 ^ (11 * size f + 9)

theorem nodes (f : F n P) (p : P) :
    ∃ l : List (Node f p), l.length ≤ capacity f ∧ ∀ s, s ∈ l := by
  classical
  obtain ⟨xs,b,h⟩ := common_bound f p
  let select (D : Label n P) : Option (Node f p) :=
    if e : Generated f p D then some ⟨D,e⟩ else none
  refine ⟨xs.filterMap select,Nat.le_trans (List.length_filterMap_le ..) b,?_⟩
  rintro ⟨D,k⟩
  exact List.mem_filterMap.mpr ⟨D,h D (.inl k),by simp [select,k]⟩

namespace Orders
variable (O : Orders f p)

def arrow (s : Node f p) (v : (O s).Profile) (t : Node f p) :=
  SR p ((O s).prestate p v) t.val

inductive Initial : Node f p → Prop where
  | root {s} : SR p (· = f) s.val → Initial s
  | step {s t} : Initial s → consistent s.val → (v : (O s).Profile) →
      O.arrow s v t → Initial t

def first : PoolOf f p := fun s => O.Initial s ∧ consistent s.val

def total (A : PoolOf f p) (s : Node f p) :=
  ∀ v : (O s).Profile, ∃ t, A t ∧ O.arrow s v t

def e2 (A : PoolOf f p) : PoolOf f p := fun s => A s ∧ O.total A s

/-- All tests in a round use the same old marks and the current set of states.
A mark at a removed state cannot be used, even as a base case. -/
def paint (A : PoolOf f p) (e : Event n P) (M : PoolOf f p) : PoolOf f p :=
  fun s => M s ∨ (A s ∧ ∀ v, e.fires (O s) v → ∃ t, A t ∧ O.arrow s v t ∧ M t)

def marks (A : PoolOf f p) (e : Event n P) :=
  Rounds.iter (O.paint A e) (fun s => A s ∧ s.val e.target)

def e3 (e : Event n P) (A : PoolOf f p) : PoolOf f p :=
  fun s => A s ∧ (s.val e.formula → O.marks A e (capacity f) s)

theorem mark_bound (A : PoolOf f p) (e : Event n P) (s : Node f p) :
    (∃ i, O.marks A e i s) ↔ O.marks A e (capacity f) s := by
  obtain ⟨l,b,h⟩ := nodes f p
  exact Rounds.bounded l h (O.marks A e) (fun _ _ eq => congrArg (O.paint A e) eq)
    (fun _ _ m => Or.inl m) _ b s

theorem terminal_marks (A : PoolOf f p) (e : Event n P) :
    O.marks A e (capacity f) = O.marks A e (capacity f + 1) := by
  obtain ⟨l,b,h⟩ := nodes f p
  exact Rounds.rising l h (O.marks A e) (fun _ _ eq => congrArg (O.paint A e) eq)
    (fun _ _ m => Or.inl m) _ b

structure Stable (A : PoolOf f p) : Prop where
  initial : ∀ s, A s → O.first s
  serial : ∀ s, A s → O.total A s

variable {O} {A : PoolOf f p}
namespace Stable
variable (h : O.Stable A)

def live : Live f p where
  kept D := ∃ g : Generated f p D, A ⟨D,g⟩
  generated _ k := k.choose
  valid D k := (h.initial ⟨D,k.choose⟩ k.choose_spec).2
  order D k := O ⟨D,k.choose⟩
  total D k v := by
    obtain ⟨t,a,d⟩ := h.serial ⟨D,k.choose⟩ k.choose_spec v
    exact ⟨t.val,⟨t.property,a⟩,d⟩

abbrev node (s : h.live.Vertex) : Node f p := ⟨s.val,s.property.choose⟩
abbrev vertex (s : Node f p) (k : A s) : h.live.Vertex := ⟨s.val,s.property,k⟩

theorem transfer (e : Event n P) (k : Nat) (s : h.live.Vertex) :
    O.marks A e k (h.node s) ↔ h.live.board.mark e k s := by
  induction k generalizing s with
  | zero => exact ⟨And.right,fun a => ⟨s.property.choose_spec,a⟩⟩
  | succ k ih =>
    constructor
    · rintro (m|⟨_,m⟩)
      · exact Or.inl ((ih s).mp m)
      refine Or.inr fun v w => ?_
      obtain ⟨t,a,d,b⟩ := m v w
      exact ⟨h.vertex t a,d,(ih _).mp b⟩
    · rintro (m|m)
      · exact Or.inl ((ih s).mpr m)
      refine Or.inr ⟨s.property.choose_spec,fun v w => ?_⟩
      obtain ⟨t,d,b⟩ := m v w
      exact ⟨h.node t,t.property.choose_spec,d,(ih _).mpr b⟩

theorem terminal_iff (e : Event n P) (s : h.live.Vertex) (occ : s.val e.formula) :
    O.marks A e (capacity f) (h.node s) ↔ h.live.board.Realized e.formula s := by
  rw [← O.mark_bound,Board.realized_iff_marked (B := h.live.board) (s := s) occ]
  exact exists_congr fun k => h.transfer e k s

end Stable
end Orders
end ATL.Hintikka.Tableau
