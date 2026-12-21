import ATL.Encoding.RelationCircuit

namespace ATL.Encoding.Listed.Relation.VM

variable {q r : Nat}

theorem position {n : Nat} (i : Fin n) : (List.finRange n).idxOf i = i.val := by
  have g := (List.nodup_finRange n).idxOf_getElem i.val (by simp)
  rw [List.getElem_finRange] at g
  exact g

theorem column (s : Fin q) (t : Fin r) (ys : List (Fin r)) :
    (ys.map fun j => (s,j)).idxOf (s,t) = ys.idxOf t := by
  induction ys with
  | nil => rfl
  | cons u us ih =>
    by_cases h : u = t
    · simp [h]
    · have e : (s,u) ≠ (s,t) := by simp [h]
      simp only [List.map_cons,List.idxOf_cons,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr e,cond_false,ih]

theorem row (s : Fin q) (t : Fin r) (xs : List (Fin q)) (h : s ∈ xs) :
    (xs.flatMap fun i => (List.finRange r).map fun j => (i,j)).idxOf (s,t) =
      xs.idxOf s * r + t.val := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.flatMap_cons,List.idxOf_append]
    by_cases eq : i = s
    · subst i
      rw [if_pos (List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩),column,position,
        List.idxOf_cons_self,Nat.zero_mul,Nat.zero_add]
    · have no : (s,t) ∉ (List.finRange r).map (fun j => (i,j)) := by simp [eq]
      have m : s ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      rw [if_neg no,ih m,List.length_map,List.length_finRange,List.idxOf_cons,
        beq_eq_false_iff_ne.mpr eq,cond_false,Nat.succ_mul]
      omega

theorem rowMajor (i : Key q r) : addr i = i.1.val*r+i.2.val := by
  unfold addr pairs
  rw [row i.1 i.2 _ (List.mem_finRange _),position]

end ATL.Encoding.Listed.Relation.VM
