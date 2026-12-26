import ATL.Complexity.ATSClauseTransfer

/-! MC-011. The variable bound in an input header can be much larger
than the list of clauses. Give each variable its first occurrence as
address. Repeated occurrences use the same address, including across
clauses and changes of sign. The number of available slots is 3n. -/
namespace ATL.Complexity.ATSClauses
variable {m n : Nat} (x : Instance m n)

def ids : List (Fin m) :=
  (List.finRange n).flatMap fun j =>
    (List.finRange 3).map fun i => (x.clause j i).1

theorem ids_length : (ids x).length = 3*n := by
  simp [ids,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem id_mem (j : Fin n) (i : Fin 3) : (x.clause j i).1 ∈ ids x :=
  List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

/-- The default is used only to extend assignments to unused names. -/
def slot (a : Fin m) : Fin (3*n) :=
  if h : a ∈ ids x then
    ⟨(ids x).idxOf a,by rw [← ids_length x]; exact List.idxOf_lt_length_of_mem h⟩
  else ⟨0,Nat.mul_pos (by decide) x.positive⟩

def restore (i : Fin (3*n)) : Fin m :=
  (ids x)[i.val]'(by rw [ids_length]; exact i.isLt)

theorem restore_slot (a : Fin m) (h : a ∈ ids x) : restore x (slot x a) = a := by
  simp only [restore,slot,dif_pos h]
  exact List.getElem_idxOf _

def compact : Instance (3*n) n where
  clause j i := (slot x (x.clause j i).1,(x.clause j i).2)
  positive := x.positive

theorem compact_sat : Satisfiable (compact x) ↔ Satisfiable x := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun a => v (slot x a),h⟩
  · rintro ⟨v,h⟩
    refine ⟨fun i => v (restore x i),fun j => ?_⟩
    obtain ⟨i,e⟩ := h j
    refine ⟨i,?_⟩
    change v (restore x (slot x (x.clause j i).1)) = (x.clause j i).2
    rw [restore_slot x _ (id_mem x j i)]
    exact e

theorem compact_next :
    (M (compact x)).Satisfies (numbered (compact x)).formula.decode
      (numbered (compact x)).start ↔ Satisfiable x :=
  (numbered_next (compact x)).trans (compact_sat x)

end ATL.Complexity.ATSClauses
