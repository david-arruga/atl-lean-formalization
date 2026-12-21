import ATL.Encoding.RelationStreamRow

namespace ATL.Encoding.Listed.Relation.VM.Streams
open Forward Stack MenuControl
variable {k p q : Nat}

def elapsed (xs : List (GameRow k p q)) := (xs.map rowTime).sum

theorem batch (s : Saved) (xs : List (GameRow k p q)) (i f m l : Word) :
    Local.run prog (elapsed xs)
      (atRow {s with rows := unary xs.length} (xs.flatMap GameRow.bits ++ i) f m l p k (indexWidth q)) =
    atRow {s with rows := []} i (push (xs.flatMap dest) f)
      (push (xs.flatMap menu) m) (push (xs.flatMap label) l) p k (indexWidth q) := by
  induction xs generalizing f m l with
  | nil => rfl
  | cons x xs ih =>
    rw [show elapsed (x::xs) = rowTime x + elapsed xs by simp [elapsed],
      List.length_cons,unary,List.flatMap_cons,List.append_assoc,Local.add]
    have g := row {s with rows := unary xs.length} x (xs.flatMap GameRow.bits ++ i) f m l
    exact (congrArg (Local.run prog (elapsed xs)) g).trans (by
      rw [ih,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,push_append,push_append,push_append])

theorem batchBound (xs : List (GameRow k p q)) :
    elapsed xs ≤ (11*k+6)*(xs.flatMap GameRow.bits).length + 8*xs.length := by
  induction xs with
  | nil => simp [elapsed]
  | cons x xs ih =>
    rw [show elapsed (x::xs) = rowTime x + elapsed xs by simp [elapsed],
      List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_succ]
    have := rowBound x
    omega

def liftPilot (x : Local.State Pilot.PC) : Local.State PC := ⟨.boot x.pc,x.data⟩

theorem pilotStep (x : Local.State Pilot.PC) (h : Pilot.prog.final x.pc = false) :
    Local.step prog (liftPilot x) = liftPilot (Local.step Pilot.prog x) := by
  simp only [Local.step,liftPilot,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

def clear (i u o : Word) (k p n d : Nat) : Local.State PC :=
  ⟨.clear,(Pilot.st .done i u o k p n d 0 d).data⟩

theorem clearing (i u o : Word) (k p n d : Nat) :
    Local.run prog (o.length+1) (clear i u o k p n d) =
      atRow ⟨u,unary n,unary d,unary n⟩ i [] [] [] p k d := by
  induction o with
  | nil => rfl
  | cons x o ih => exact ih

end ATL.Encoding.Listed.Relation.VM.Streams
