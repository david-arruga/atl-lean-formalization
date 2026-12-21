import ATL.Encoding.ArrivalMenuControl

/-! Restore tag order, write the number of hits and emit all selected
fields. Output words are represented by a stack, last bit on top. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State

def push (v o : Word) := v.reverse ++ o

theorem push_append (x y o : Word) : push (x ++ y) o = push y (push x o) := by
  simp [push,List.append_assoc]

theorem reverse_tags (j : Job) (n : Nat) (s d o : Word) :
    run s.length (turn j n s d o) = turn j n [] (push s d) o := by
  induction s generalizing d with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,run,step,ih]
    simp [push,List.append_assoc]

theorem hit_header (j : Job) (n : Nat) (s o : Word) :
    run (n+1) (hitCount j n s o) = putTags j s (push (putHeader n []) o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [run,step,ih,putHeader]
    simp [push,List.append_assoc]

theorem send_tags (j : Job) (s o : Word) :
    run (s.length+1) (putTags j s o) = ask {j with action := j.action+1} (push s o) := by
  induction s generalizing o with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,run,step,ih]
    simp [push,List.append_assoc]

def drain (ts : List Word) :=
  ts.flatten.length + 1 + (ts.length+1) + (ts.flatten.length+1)

theorem flush (j : Job) (ts : List Word) (o : Word) :
    let y := Head.collect ts Head.empty
    run (drain ts) (turn j y.hits y.bits [] o) =
      ask {j with action := j.action+1} (push (Tags.proposed (ts,0)) o) := by
  simp only [Head.collect,Head.empty,List.append_nil,Nat.zero_add,Tags.proposed,push_append]
  have e : run (ts.flatten.length+1) (turn j ts.length ts.flatten.reverse [] o) =
      hitCount j ts.length ts.flatten o := by
    have h := reverse_tags j ts.length ts.flatten.reverse [] o
    rw [List.length_reverse] at h
    rw [add,h]
    simp [run,step,push]
  rw [drain,add,add (ts.flatten.length+1),e,hit_header,send_tags]

end ATL.Encoding.Listed.Forward.MenuControl
