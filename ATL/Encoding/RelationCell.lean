import ATL.Encoding.RelationNestCost

/-! After reading the old cell, emit the forward clause, the optional
reverse clause on the same pair and the store instruction. -/
namespace ATL.Encoding.Listed.Relation.VM.Cell
open Forward Script RelationCheck
open Gather (push push_append)

def store := emitBit true ⋄ emitBit true ⋄ emitBit true ⋄ emitBit false
def clause (back : Bool) := if back then mirror (Nest.writer true) else lit true
def write (back : Bool) :=
  Nest.writer false ⋄ gate true ⋄ clause back ⋄ gate true ⋄ store

variable {q r p : Nat} (xs : Menu (Fin q)) (ys : Menu (Fin r)) (back : Bool)

def second : Expr (Key q r) :=
  if back then VM.test (fun j i => (i,j)) ys xs else .lit true

def tail :=
  (VM.test Prod.mk xs ys).bits addr ++ [true,true,false,true] ++
    (second xs ys back).bits addr ++ [true,true,false,true] ++ emit

def extra := if back then Nest.time true r (Nest.erase ys) (Nest.erase xs) else 3

def time :=
  Nest.time false r (Nest.erase xs) (Nest.erase ys) + (4+(extra xs ys back+(4+4)))

variable (l h o : Word)

theorem reverse :
    Runs (clause back) (Nest.frame xs ys r l h o)
      (Nest.frame xs ys r l h (push ((second xs ys back).bits addr) o))
      (extra xs ys back) := by
  cases back with
  | false => exact writeLit _ true
  | true => exact reflectRun (Nest.reverse xs ys h l o)

theorem writeStore (x : Data) :
    Runs store x {x with out := push emit x.out} 4 :=
  .seq (.act _ _) (.seq (.act _ _) (.seq (.act _ _) (.act _ _)))

theorem run :
    Runs (write back) (Nest.frame xs ys r l h o)
      (Nest.frame xs ys r l h (push (tail xs ys back) o)) (time xs ys back) := by
  let a := push ((VM.test Prod.mk xs ys).bits addr) o
  let b := push [true,true,false,true] a
  let c := push ((second xs ys back).bits addr) b
  let d := push [true,true,false,true] c
  rw [tail,push_append,push_append,push_append,push_append]
  exact .seq (Nest.forward xs ys l h o) (.seq (writeGate (Nest.frame xs ys r l h a) true)
    (.seq (reverse xs ys back l h b) (.seq (writeGate (Nest.frame xs ys r l h c) true)
      (writeStore (Nest.frame xs ys r l h d)))))

variable (X : Table q p) (Y : Table r p) (i : Key q r)

def instruction := (cellCode X Y back i).bits addr ++ emit

theorem eq :
    instruction back X Y i =
      (Expr.read i).bits addr ++ tail (X.menu i.1) (Y.menu i.2) back := by
  simp only [instruction,cellCode,Expr.bits,tail,second,List.append_assoc]

def budget (N : Nat) := 2*Nest.budget N + 15

theorem bound (N : Nat) (hq : q ≤ N) (hr : r ≤ N) (a : Fits xs N) (b : Fits ys N) :
    time xs ys back ≤ budget N := by
  have g := Nest.bound false hr hq hr a b
  have h := Nest.bound true hr hr hq b a
  unfold time budget extra
  split <;> omega

end ATL.Encoding.Listed.Relation.VM.Cell
