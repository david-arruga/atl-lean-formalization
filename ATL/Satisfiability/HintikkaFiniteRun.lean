import ATL.Satisfiability.HintikkaInvariant

/-! Finite bounds from construction to positional truth. The construction
rounds are sets of PR labels, not a time bound for a machine. -/
namespace ATL.Hintikka.Tableau
open Form Board
variable {n : Nat} {P : Type} {f : F n P} {p : P}

namespace Orders
variable (O : Orders f p)

def expandOnce (A : PoolOf f p) : PoolOf f p :=
  fun t => A t ∨ ∃ s, A s ∧ consistent s.val ∧ ∃ v, O.arrow s v t

def construct := Rounds.iter O.expandOnce (fun s => SR p (· = f) s.val)

theorem construct_sub (k : Nat) (s : Node f p) (a : O.construct k s) : O.Initial s := by
  induction k generalizing s with
  | zero => exact .root a
  | succ k ih =>
    rcases a with h|⟨t,h,c,v,d⟩
    · exact ih s h
    · exact .step (ih t h) c v d

theorem construct_complete (s : Node f p) (h : O.Initial s) : ∃ k, O.construct k s := by
  induction h with
  | root a => exact ⟨0,a⟩
  | @step u t _ c v d ih =>
    obtain ⟨k,b⟩ := ih
    exact ⟨k+1,Or.inr ⟨u,b,c,v,d⟩⟩

theorem construction : O.construct (capacity f) = O.Initial := by
  obtain ⟨xs,b,c⟩ := nodes f p
  funext s
  exact propext ⟨O.construct_sub _ s,fun h => (Rounds.bounded xs c O.construct
    (fun _ _ e => congrArg O.expandOnce e) (fun _ _ a => Or.inl a)
      _ b s).mp (O.construct_complete s h)⟩

theorem menu (s : Node f p) : 0 < (O s).width ∧ (O s).width ≤ 2 * (11 * size f + 9) := by
  obtain ⟨r,h,b⟩ := has_order s.property
  have pos := (List.perm_ext_iff_of_nodup (O s).posDistinct r.posDistinct).mpr
    (fun a => ((O s).positive a).trans (r.positive a).symm)
  have neg := (List.perm_ext_iff_of_nodup (O s).negDistinct r.negDistinct).mpr
    (fun a => ((O s).negative a).trans (r.negative a).symm)
  have eq : (O s).width = r.width := by unfold Order.width; rw [pos.length_eq,neg.length_eq]
  rw [eq]
  exact ⟨h,b⟩

end Orders

namespace Live
variable (L : Live f p)

theorem finite_carrier :
    ∃ xs : List L.Carrier, xs.length ≤ capacity f * (11 * size f + 10) ∧ ∀ x, x ∈ xs := by
  obtain ⟨vs,b,h⟩ := L.finite_vertices
  let k := (vocabulary f p).length + 1
  let row (s : L.Vertex) := (List.finRange k).map (fun i => (s,i))
  refine ⟨vs.flatMap row,?_,?_⟩
  · have len (l : List L.Vertex) : (l.flatMap row).length = l.length * k := by
      induction l with
      | nil => simp
      | cons s l ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
        simp [row,Nat.add_comm]
    rw [len]
    exact Nat.mul_le_mul b (Nat.succ_le_succ (bound_length f p))
  · rintro ⟨s,i⟩
    exact List.mem_flatMap.mpr ⟨s,h s,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

end Live

namespace Orders
variable {O : Orders f p} {l : List (Event n P)}

theorem finite_model (a : O.Agenda l) (d : O.IsOpen l) :
    ∃ (S : Type) (M : Model (Fin n) S P) (s : S) (xs : List S),
      xs.length ≤ capacity f * (11 * size f + 10) ∧ (∀ x, x ∈ xs) ∧
      (∀ z i, ∃ k : Nat, 0 < k ∧ k ≤ 2 * (11 * size f + 9) ∧ M.Action z i = Fin k) ∧
      M.SatisfiesPositional (core f) s := by
  let H := O.stable_final l
  let L := H.live
  obtain ⟨xs,b,m⟩ := L.finite_carrier
  obtain ⟨r⟩ := L.schedule (finished a)
  obtain ⟨t,u,y⟩ := d
  let z : L.Carrier := (H.vertex t u,0)
  refine ⟨L.Carrier,expand r.game (Cycle.labels L.board _),z,xs,b,m,?_,r.positional (z := z) y⟩
  intro w i
  have v := O.menu (H.node w.1)
  exact ⟨_,v.1,v.2,rfl⟩

end Orders
end ATL.Hintikka.Tableau
