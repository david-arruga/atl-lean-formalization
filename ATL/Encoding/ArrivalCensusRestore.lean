import ATL.Encoding.ArrivalCensusRow

/-! A sweep of an arbitrary validated list of rows followed by the
inverse transfer of every bit and every spent row mark. -/
namespace ATL.Encoding.Listed.Forward.Census
open MenuControl Slices Tags
variable {k p : Nat}

def elapsed (d : Nat) (rs : List (Part k p)) := (rs.map (rowTime d)).sum

theorem batch (d : Nat) (rs : List (Part k p)) (i s : Word) (r v : Nat) (h : Feed.Fits d rs) :
    Local.run prog (elapsed d rs) (boundary (rs.flatMap Feed.raw ++ i) s rs.length r p k d v) =
      boundary i (push (rs.flatMap Feed.raw) s) 0 (r+rs.length) p k d (v+rs.length+volume rs) := by
  induction rs generalizing r s v with
  | nil => rfl
  | cons y ys ih =>
    rw [show elapsed d (y::ys) = rowTime d y + elapsed d ys from rfl,
      List.flatMap_cons,List.append_assoc,List.length_cons,Local.add,
      row _ _ _ _ _ _ _ _ _ (h y (by simp)),
      ih _ _ _ (fun z hz => h z (List.mem_cons_of_mem _ hz)),push_append]
    rw [show volume (y::ys) = entries y.menus + volume ys from rfl,
      show r+1+ys.length = r+(ys.length+1) by omega]
    congr 1
    omega

theorem rewind (i s : Word) (r p k d v : Nat) :
    Local.run prog (s.length+1) (st .rewind i s 0 r p k d 0 0 0 0 v) =
      st .rows (push s i) [] 0 r p k d 0 0 0 0 v := by
  induction s generalizing i with
  | nil => rfl
  | cons x s ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (s.length+1) (st .rewind (x::i) s 0 r p k d 0 0 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc]

def endAt (i : Word) (p k q d v : Nat) := st .rows i [] q 0 p k d 0 0 0 0 v

theorem rows (i : Word) (n r p k d v : Nat) :
    Local.run prog r (st .rows i [] n r p k d 0 0 0 0 v) =
      endAt i p k (n+r) d v := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [show n+r.succ = n+1+r by omega]
    exact ih (n+1)

end ATL.Encoding.Listed.Forward.Census
