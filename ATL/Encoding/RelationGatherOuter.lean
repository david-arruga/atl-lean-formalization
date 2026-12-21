import ATL.Encoding.RelationGatherKey

namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

def outer (m : Word) (ts rs : List Line) (d o : Word) :=
  st .outer (actions ts) m [] [] [] (actions rs) [] (destinations rs ++ d) [] o

def piece (m : Word) (x : Spine) (rs : List Line) :=
  if key m x then block (replies m x rs) else []

def callTime (m : Word) (x : Spine) (rs : List Line) :=
  if key m x then innerTime m x rs else 0

def stepTime (m : Word) (x : Spine) (rs : List Line) :=
  keyTime m x + (callTime m x rs + 1) + ((pack x).length + 1)

def blocks (m : Word) (ts rs : List Line) := ts.flatMap fun r => piece m r.1 rs
def total (m : Word) (ts rs : List Line) := (ts.map fun r => stepTime m r.1 rs).sum

variable (l m : Word) (x : Spine) (ts rs : List Line) (d o : Word)

theorem call (hx : x.length = m.length) (ok : fits m rs) :
    Local.run prog (callTime m x rs+1)
      (st (.candidate (key m x)) l m [] (pack x) [] (actions rs) [] (destinations rs ++ d) [] o) =
    st .release l m [] (pack x) [] (actions rs) [] (destinations rs ++ d) []
      (push (piece m x rs) o) := by
  unfold callTime piece
  cases key m x with
  | false => rfl
  | true => exact group l m x d o rs hx ok

theorem step (n : Nat) (hx : x.length = m.length) (ok : fits m rs) :
    Local.run prog (stepTime m x rs) (outer m ((x,n)::ts) rs d o) =
      outer m ts rs d (push (piece m x rs) o) :=
  join (join (identify (actions ts) m (actions rs) (destinations rs ++ d) o x hx)
    (call (actions ts) m x rs d o hx ok))
    (release (actions ts) m (pack x) (actions rs) (destinations rs ++ d) (push (piece m x rs) o))

theorem walk (ht : fits m ts) (ok : fits m rs) :
    Local.run prog (total m ts rs) (outer m ts rs d o) =
      outer m [] rs d (push (blocks m ts rs) o) := by
  induction ts generalizing o with
  | nil => rfl
  | cons r ts ih =>
    obtain ⟨z,n⟩ := r
    rw [blocks,List.flatMap_cons,push_append]
    exact join (step m z ts rs d o n (ht (z,n) (by simp)) ok)
      (ih _ (fun r h => ht r (by simp [h])))

def encoded (gs : List (List Nat)) := gs.flatMap block ++ [false]

theorem blocks_eq : blocks m rs rs = (groups m rs).flatMap block := by
  rw [groups,List.flatMap_map,filtered]
  rfl

end ATL.Encoding.Listed.Relation.VM.Gather
