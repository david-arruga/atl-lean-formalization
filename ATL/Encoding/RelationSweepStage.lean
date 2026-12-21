import ATL.Encoding.RelationSweepRows

namespace ATL.Encoding.Listed.Relation.VM.Sweep
open Forward Physical RelationCheck
open Gather (push push_append)

def store (o : Word) : Script.Data := {Stack.uniform [] with out := o}

theorem barrierRun (o : Word) :
    Script.Runs fence (store o) (store (push barrier o)) 4 :=
  .seq (.act _ _) (.seq (.act _ _) (.seq (.act _ _) (.act _ _)))

variable {q r p : Nat} (back : Bool) (X : Table q p) (Y : Table r p)

def start (o : Word) : State back := .row (table X) (table Y) (width r) (place o)
def finish (o : Word) : State back :=
  .close (table X) (table Y) (width r) (Local.install (Script.exitAt fence (store o)))
def time := rowTime back X Y (List.finRange q) + (resetCost X+1+10)

theorem code :
    cycleBits X Y back = payload back X Y (List.finRange q) ++ barrier := by
  simp only [cycleBits,stage,emitAll,sweep,pairs,List.flatMap_map,List.flatMap_assoc,
    payload,written,Cell.instruction]

theorem first (o : Word) :
    (machine back).First (start back X Y o) (time back X Y)
      (finish back X Y (push (cycleBits X Y back) o)) := by
  let out := push (payload back X Y (List.finRange q)) o
  have g := Script.physical (barrierRun out)
  have h := Initial.transport g (machine back) (State.close (table X) (table Y) (width r))
    (fun _ _ => rfl) (fun _ => rfl)
  have u := Cursor.reset [] (Rows.menus X).reverse q
  rw [show push (Rows.menus X).reverse [] = Rows.menus X by simp [Gather.push]] at u
  have b := u.thenRun (machine back) (State.resetX (table Y) (width r) (place out))
    (resetXLink _ _ _) (fun _ => rfl) h
  have c := rows back X Y (List.finRange q) [] o 0 (order q)
    (s := finish back X Y (push barrier out)) (t := resetCost X+1+10)
  rw [List.length_finRange,Nat.zero_add,show push (fields X (List.finRange q)) [] =
    (Rows.menus X).reverse by simp [Gather.push]; rfl] at c
  rw [code,push_append]
  exact c b

end ATL.Encoding.Listed.Relation.VM.Sweep
