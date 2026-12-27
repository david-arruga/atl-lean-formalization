import ATL.Complexity.ATSFlagVector

/-! Indexed descriptions of the two recursive CNF passes. The prefix
volume, not the current clause number, locates the auxiliary block. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses Access
variable {m : Nat}

def units (m b t : Nat) (v : Bool) :=
  triple (CNF.unit (CNF.aux m b t) v)

def links (b t : Nat) (c : List (CNF.Lit m)) :=
  (List.finRange c.length).map fun i => triple (CNF.link b (t+i.val) (c.get i))

theorem chain_map (b t : Nat) (c : List (CNF.Lit m)) :
    (CNF.chain b t c).map triple = links b t c ++ [units m b (t+c.length) false] := by
  induction c generalizing t with
  | nil => rfl
  | cons l c ih =>
    rw [CNF.chain,List.map_cons,ih]
    simp only [links,List.length_cons,List.finRange_succ,List.map_cons,List.map_map,
      Function.comp_def,Fin.val_zero,Nat.add_zero,Fin.val_succ,List.get_cons_zero,
      List.cons_append]
    rw [show t+(c.length+1) = t+1+c.length by omega]
    congr 3
    funext i
    rw [show t+(i.val+1) = t+1+i.val by omega]
    rfl

def group (b t : Nat) (c : List (CNF.Lit m)) :=
  units m b t true :: (links b t c ++ [units m b (t+c.length) false])

def groups (b t : Nat) (f : CNF.Form m) :=
  (List.finRange f.length).flatMap fun i =>
    group b (t + CNF.volume (f.take i.val)) (f.get i)

theorem rows_map (b t : Nat) (f : CNF.Form m) :
    (CNF.rows b t f).map triple = groups b t f ++ [triple (CNF.taut m b)] := by
  induction f generalizing t with
  | nil => rfl
  | cons c f ih =>
    rw [CNF.rows,List.map_cons,List.map_append,chain_map,ih]
    simp only [groups,List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      Fin.val_zero,List.take_zero,CNF.volume_nil,Nat.add_zero,List.get_cons_zero,
      Fin.val_succ,List.take_succ_cons,CNF.volume_cons,group,
      List.cons_append,List.append_assoc,units]
    simp only [show ∀ i, t+(c.length+1+i) = t+c.length+1+i by intro; omega]
    rfl

theorem table_rows (f : CNF.Form m) :
    table (CNF.translate f) = groups (CNF.volume f) 0 f ++
      [triple (CNF.taut m (CNF.volume f))] := by
  rw [← rows_map]
  apply List.ext_getElem
  · simp [table,CNF.count,CNF.rows_length]
  · intro j h k
    simp [table,CNF.translate]
    rfl

end ATL.Complexity.ATSRetained.Family
