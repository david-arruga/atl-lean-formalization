import ATL.Encoding.ListedRequestComparison

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

def nodes (x : Source) :=
  x.total fun s => (build (x.rows s).menus).actions

theorem row_cells {k p q : Nat} (r : Row k p q) :
    (build r.menus).actions + 1 = r.build.2 := by
  obtain ⟨_,e,_,h⟩ := build_eq r.menus
  rw [h,e,generate_eq]
  rfl

theorem nodes_eq (x : Source) : nodes x + x.states.val = x.profileCells := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun i => (build (x.rows i).menus).actions).sum + ss.length =
      (ss.map fun i => (x.rows i).build.2).sum := by
    induction ss with
    | nil => rfl
    | cons i ss ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have := row_cells (x.rows i)
      omega
  simpa only [List.length_finRange,nodes,Source.profileCells,Source.total] using aux (List.finRange x.states.val)

def projections (w : Walk) (x : Source) :=
  x.total fun s => entries (x.rows s).menus * per w x.players.val

theorem projections_eq (w : Walk) (x : Source) :
    projections w x = profiles (prefixOf x) * per w x.players.val := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun i => entries (x.rows i).menus * per w x.players.val).sum =
        (ss.map fun i => entries (x.rows i).menus).sum * per w x.players.val := by
    induction ss with
    | nil => simp
    | cons i ss ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
  exact aux _

theorem measured_reads (w : Walk) (x : Source)
    (read : Fin x.states.val → Read x.players.val x.atoms.val x.states.val) :
    x.total (fun i => (run w (read i) (x.rows i).menus).reads) = projections w x := by
  simp only [run_eq,projections]

theorem restart_formula (x : Source) :
    2*projections .restart x = projections .cursor x * (x.players.val+1) := by
  rw [projections_eq,projections_eq]
  simp only [per]
  rw [Nat.mul_left_comm,double_triangle,Nat.mul_assoc]

theorem strict (x : Source) (h : 2 ≤ x.players.val) :
    projections .cursor x < projections .restart x := by
  rw [projections_eq,projections_eq]
  apply Nat.mul_lt_mul_of_pos_left
  · simp only [per]
    have hi := Nat.mul_le_mul_right (x.players.val+1) h
    have := double_triangle x.players.val
    omega
  · exact Nat.lt_of_lt_of_le x.states.property (each_state x)

theorem one (x : Source) (h : x.players.val = 1) :
    projections .cursor x = projections .restart x := by
  rw [projections_eq,projections_eq,h]
  rfl

end ATL.Encoding.Listed.Wire.Pull.Path
