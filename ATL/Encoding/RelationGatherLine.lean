import ATL.Encoding.RelationGatherHit

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

def chunk (z : Spine) := Layer.chunk (pack z)
def answer (n : Nat) := true :: putHeader n []
def inner (l m : Word) (x : Spine) (y v d e o : Word) :=
  st .inner l m [] (pack x) [] y v d e o

def testTime (m : Word) (x z : Spine) :=
  ((pack z).length+1 + tests x z) + (m.length+1) + ((pack x).length+1)

def lineTime (m : Word) (x : Spine) (r : Line) := testTime m x r.1 + (r.2+1) + 1

variable (l m : Word) (x : Spine) (y v d e o : Word)

theorem compared (z : Spine) (hx : x.length = m.length) (hz : z.length = m.length) :
    Local.run prog (testTime m x z) (st .skip l m [] (pack x) [] (chunk z ++ y) v d e o) =
      st (.emit (hit m x z)) l m [] (pack x) [] y (push (chunk z) v) d e (mark (hit m x z) o) := by
  let a := putHeader (pack z).length []
  have h := skip l m [] (pack x) [] (pack z ++ y) v d e o (pack z).length
  have g := pick l m [] [] [] y (push a v) d e o true x z hx hz
  simp only [List.append_nil,Bool.true_and] at g
  have t := restoreMask l [] (push m []) [] (push (pack x) []) y (push (pack z) (push a v))
    d e o (hit m x z)
  have f := restoreRef l m [] [] (push (pack x) []) y (push (pack z) (push a v)) d e o (hit m x z)
  have eq : chunk z = a ++ pack z := by unfold a chunk Layer.chunk; rw [← putHeader_append]; rfl
  have u := join (join (join h g) t) (by
    simp only [push,List.append_nil,List.reverse_reverse] at f ⊢
    exact f : Local.run prog ((push (pack x) []).length+1)
      (st (.reset (hit m x z)) l (push (push m []) []) [] [] (push (pack x) [])
        y (push (pack z) (push a v)) d e o) =
      st (.emit (hit m x z)) l m [] (pack x) [] y (push (pack z) (push a v)) d e (mark (hit m x z) o))
  rw [eq,push_append,List.append_assoc]
  simp only [push,List.append_nil,List.length_reverse,a] at u ⊢
  rw [← putHeader_append,List.nil_append]
  exact u

theorem line (z : Spine) (n : Nat) (hx : x.length = m.length) (hz : z.length = m.length) :
    Local.run prog (lineTime m x (z,n))
      (inner l m x (chunk z ++ y) v (putHeader n d) e o) =
    inner l m x y (push (chunk z) v) d (push (putHeader n []) e)
      (if hit m x z then push (answer n) o else o) := by
  have a := compared l m x y v (putHeader n d) e o z hx hz
  have g := emit l m [] (pack x) [] y (push (chunk z) v) d e (mark (hit m x z) o) (hit m x z) n
  have h : Local.step prog (inner l m x (chunk z ++ y) v (putHeader n d) e o) =
      st .skip l m [] (pack x) [] (chunk z ++ y) v (putHeader n d) e o := by
    have ne : chunk z ≠ [] := by
      intro t
      have := congrArg List.length t
      simp [chunk,Layer.chunk,putHeader_length] at this
    cases t : chunk z <;> first | contradiction | rfl
  rw [lineTime,Local.run,h]
  have b := join a g
  cases t : hit m x z <;>
    simp only [t,inner,mark,answer,push,List.reverse_cons,List.append_assoc,List.singleton_append,
      if_true,Bool.false_eq_true,if_false] at b ⊢ <;> exact b

end ATL.Encoding.Listed.Relation.VM.Gather
