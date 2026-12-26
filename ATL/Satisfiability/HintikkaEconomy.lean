import ATL.Satisfiability.HintikkaCompact

/-! Extract with one slot per entry in a sufficient label cover, plus
one initial slot. Bounds are in nodes of the original implication tree. -/
namespace ATL.Hintikka.Tableau
open Form Board
variable {n : Nat} {P : Type} {p : P} {f : F n P}

namespace Live
variable (L : Live f p) (xs : List (F n P))
  (cover : ∀ s : L.Vertex, Sub s.val (· ∈ xs))
include cover

theorem short_schedule (done : L.board.Finished) : Nonempty (L.board.Cycle xs.length) := by
  obtain ⟨r⟩ := Board.ranked done
  let jobs := f :: xs
  exact ⟨⟨r,jobs.get,fun s g d =>
    List.mem_iff_get.mp (show g ∈ jobs from .tail _ (cover s g d))⟩⟩

theorem short_menu (s : L.Vertex) : (L.board.order s).width ≤ 2 * xs.length := by
  obtain ⟨r,a,b⟩ := order_exists xs (cover s)
  let o := L.board.order s
  have pos := o.posDistinct.length_le_of_subset (l₂ := r.pos)
    (fun {x} m => (r.positive x).mpr ((o.positive x).mp m))
  have neg := o.negDistinct.length_le_of_subset (l₂ := r.negs)
    (fun {x} m => (r.negative x).mpr ((o.negative x).mp m))
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans pos a) (Nat.le_trans neg b))
    (by rw [Nat.two_mul]; exact Nat.le_refl _)

theorem short_states :
    ∃ ys : List (Cycle.State L.Vertex xs.length),
      ys.length ≤ 2 ^ xs.length * (xs.length + 1) ∧ ∀ z, z ∈ ys := by
  classical
  let select (D : Label n P) : Option L.Vertex :=
    if e : L.kept D then some ⟨D,e⟩ else none
  let vs := (masks xs).filterMap select
  have b : vs.length ≤ 2 ^ xs.length := by
    rw [← masks_length xs]
    exact List.length_filterMap_le ..
  have all (s : L.Vertex) : s ∈ vs :=
    List.mem_filterMap.mpr ⟨s.val,mem_masks xs s.val (cover s),by simp [select,s.property]⟩
  let row (s : L.Vertex) := (List.finRange (xs.length + 1)).map fun i => (s,i)
  refine ⟨vs.flatMap row,?_,?_⟩
  · have len (l : List L.Vertex) : (l.flatMap row).length = l.length * (xs.length + 1) := by
      induction l with
      | nil => simp
      | cons s l ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
        simp [row,Nat.add_comm]
    rw [len]
    exact Nat.mul_le_mul_right _ b
  · rintro ⟨s,i⟩
    exact List.mem_flatMap.mpr ⟨s,all s,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

theorem economical (h : L.Open) {b : Nat} (bound : xs.length ≤ b) :
    ∃ (T : Type) (M : Model (Fin n) T P) (s : T) (ys : List T),
      ys.length ≤ 2 ^ b * (b + 1) ∧ (∀ x, x ∈ ys) ∧
      (∀ z i, ∃ k : Nat, 0 < k ∧ k ≤ 2 * b ∧ M.Action z i = Fin k) ∧
      M.Satisfies (core f) s ∧ M.SatisfiesPositional (core f) s := by
  obtain ⟨ys,len,m⟩ := L.short_states xs cover
  obtain ⟨r⟩ := L.short_schedule xs cover h.1
  obtain ⟨D,d,g⟩ := h.2
  let z : Cycle.State L.Vertex xs.length := (⟨D,d⟩,0)
  let M := expand r.game (Cycle.labels L.board xs.length)
  have sat : M.SatisfiesPositional (core f) z := r.positional (z := z) g
  refine ⟨_,M,z,ys,Nat.le_trans len (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) bound)
    (Nat.succ_le_succ bound)),m,?_,?_,sat⟩
  · intro w i
    exact ⟨_,L.board.positive w.1,Nat.le_trans (L.short_menu xs cover w.1)
      (Nat.mul_le_mul_left 2 bound),rfl⟩
  · rw [← M.satisfiesPositional_eq_of_imageFinite r.image]
    exact sat

end Live
namespace Prepare
variable {O : Orders (input p f) p} {l : List (Event n P)}

theorem linear_exponent (a : O.Agenda l) (d : O.IsOpen l) :
    let b := 14 * size f + 13
    ∃ (T : Type) (M : Model (Fin n) T P) (s : T) (ys : List T),
      ys.length ≤ 2 ^ b * (b + 1) ∧ (∀ x, x ∈ ys) ∧
      (∀ z i, ∃ k : Nat, 0 < k ∧ k ≤ 2 * b ∧ M.Action z i = Fin k) ∧
      M.Satisfies (core f) s ∧ M.SatisfiesPositional (core f) s := by
  let L := (O.stable_final l).live
  have h := L.economical (compact p f) (fun s => compact_bound (L.generated _ s.property))
    (Orders.live_open a d) (compact_length p f)
  obtain ⟨T,M,s,ys,b,m,c,t,_⟩ := h
  have win := (equivalent M s p f).mp t
  exact ⟨T,M,s,ys,b,m,c,win,by
    rw [M.satisfiesPositional_eq_of_imageFinite (fun _ => ⟨ys,fun _ => m _⟩)]
    exact win⟩

end Prepare
end ATL.Hintikka.Tableau
