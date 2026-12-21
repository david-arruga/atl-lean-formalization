import ATL.Encoding.RelationGather

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward
variable (l m u a b y v d e o : Word) (ok member : Bool)

theorem moreX (i : Nat) :
    Local.run prog (i+1) (st (.moreX ok) l m u (putHeader i a) b y v d e o) =
      st (.pick ok) l m u a (push (putHeader i []) b) y v d e o := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (true::b)

theorem moreY (i : Nat) :
    Local.run prog (i+1) (st (.moreY ok) l m u a b (putHeader i y) v d e o) =
      st (.pick ok) l m u a b y (push (putHeader i []) v) d e o := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [putHeader,putHeader]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (true::v)

theorem compare (i j : Nat) :
    Local.run prog (max i j + 1)
      (st (.compare member ok) l m u (putHeader i a) b (putHeader j y) v d e o) =
    st (.pick (ok && (!member || j == i))) l m u a (push (putHeader i []) b)
      y (push (putHeader j []) v) d e o := by
  induction i generalizing b v j with
  | zero =>
    cases j with
    | zero => simp only [Nat.max_self,beq_self_eq_true,Bool.or_true,Bool.and_true]; rfl
    | succ j =>
      have g := moreY l m u a (false::b) y (true::v) d e o (ok && !member) j
      simp only [Nat.zero_max,putHeader,push,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.append_assoc,List.singleton_append,show (j+1 == 0) = false from rfl,Bool.or_false] at *
      exact g
  | succ i ih =>
    cases j with
    | zero =>
      have g := moreX l m u a (true::b) y (false::v) d e o (ok && !member) i
      simp only [Nat.max_zero,putHeader,push,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.append_assoc,List.singleton_append,show (0 == i+1) = false from rfl,Bool.or_false] at *
      exact g
    | succ j =>
      have g := ih (true::b) (true::v) j
      simp only [putHeader,push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
      rw [show max (i+1) (j+1) = max i j + 1 by omega,show (j+1 == i+1) = (j == i) by simp]
      exact g

end ATL.Encoding.Listed.Relation.VM.Gather
