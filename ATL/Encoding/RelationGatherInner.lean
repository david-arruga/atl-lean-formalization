import ATL.Encoding.RelationGatherLine

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

def fits (m : Word) (rs : List Line) := ∀ r ∈ rs, r.1.length = m.length
def rowsTime (m : Word) (x : Spine) (rs : List Line) := (rs.map (lineTime m x)).sum
def values (ns : List Nat) := ns.flatMap answer

variable (l m : Word) (x : Spine) (y v d e o : Word)

theorem scan (rs : List Line) (hx : x.length = m.length) (ok : fits m rs) :
    Local.run prog (rowsTime m x rs)
      (inner l m x (actions rs ++ y) v (destinations rs ++ d) e o) =
    inner l m x y (push (actions rs) v) d (push (destinations rs) e)
      (push (values (replies m x rs)) o) := by
  induction rs generalizing v e o with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨z,n⟩ := r
    have a := line l m x (actions rs ++ y) v (destinations rs ++ d) e o z n hx
      (ok (z,n) (by simp))
    have b := ih (push (chunk z) v) (push (putHeader n []) e)
      (if hit m x z then push (answer n) o else o)
      (fun r h => ok r (List.mem_cons_of_mem _ h))
    have u : actions ((z,n)::rs) = chunk z ++ actions rs := rfl
    have j : destinations ((z,n)::rs) = putHeader n [] ++ destinations rs := rfl
    rw [u,j,List.append_assoc,List.append_assoc,← putHeader_append,List.nil_append,
      push_append,push_append]
    have g := join a b
    cases t : hit m x z <;>
      simp only [t,rowsTime,replies,values,List.filter_cons,List.map_cons,List.sum_cons,
        List.flatMap_cons,push_append,if_true,Bool.false_eq_true,if_false] at g ⊢ <;> exact g

theorem profiles :
    Local.run prog (v.length+1) (st .profiles l m [] (pack x) [] y v d e o) =
    st .destinations l m [] (pack x) [] (push v y) [] d e o := by
  induction v generalizing y with
  | nil => rfl
  | cons c v ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::y)

theorem rewind :
    Local.run prog (e.length+1) (st .destinations l m [] (pack x) [] y [] d e o) =
    st .release l m [] (pack x) [] y [] (push e d) [] o := by
  induction e generalizing d with
  | nil => rfl
  | cons c e ih =>
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (c::d)

def block (ns : List Nat) := true :: (values ns ++ [false])
def innerTime (m : Word) (x : Spine) (rs : List Line) :=
  rowsTime m x rs + 1 + ((actions rs).length+1) + ((destinations rs).length+1)

theorem group (rs : List Line) (hx : x.length = m.length) (ok : fits m rs) :
    Local.run prog (innerTime m x rs)
      (inner l m x (actions rs) [] (destinations rs ++ d) [] (true::o)) =
    st .release l m [] (pack x) [] (actions rs) [] (destinations rs ++ d) []
      (push (block (replies m x rs)) o) := by
  let u := false :: push (values (replies m x rs)) (true::o)
  have g := scan l m x [] [] d [] (true::o) rs hx ok
  have a := profiles l m x [] (actions rs).reverse d (destinations rs).reverse u
  have b := rewind l m x (actions rs) d (destinations rs).reverse u
  simp only [push,List.reverse_reverse,List.append_nil,List.length_reverse] at g a b
  rw [innerTime,Local.add,Local.add _ _ ((actions rs).length+1),Local.add _ (rowsTime ..),g]
  have h := join a b
  rw [Local.add] at h
  simp only [u,push,block,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
    List.append_assoc,List.singleton_append] at h ⊢
  exact h

end ATL.Encoding.Listed.Relation.VM.Gather
