import ATL.Encoding.RelationExpr

namespace ATL.Encoding.Listed.Relation.VM

def emit : Word := [true,true,true,false]
def barrier : Word := [true,true,true,true]

theorem store (w d o v : Word) (b : Bool) :
    run 4 (ready (emit ++ w) d o (b::v)) = ready w d (b::o) v := rfl

theorem clear (w d o : Word) :
    run (d.length+1) (state .erase w d [] o []) = state .reverse w [] [] o [] := by
  induction d with
  | nil => rfl
  | cons _ _ ih => exact more ih

theorem reverse (w d o : Word) :
    run (o.length+1) (state .reverse w d [] o []) = ready w (o.reverse ++ d) [] [] := by
  induction o generalizing d with
  | nil => rfl
  | cons b o ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact more (ih (b::d))

theorem replace (w d u : Word) :
    run (d.length+u.length+6) (ready (barrier ++ w) d u.reverse []) = ready w u [] [] := by
  have g : run 4 (ready (barrier ++ w) d u.reverse []) = state .erase w d [] u.reverse [] := rfl
  have h := reverse w [] u.reverse
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  rw [show d.length+u.length+6 = 4+(d.length+1)+(u.length+1) by omega]
  exact join (join g (clear w d u.reverse)) h

variable {α : Type}

def emitAll (addr : α → Nat) (xs : List (Expr α)) :=
  xs.flatMap fun x => x.bits addr ++ emit

def emitTime (addr : α → Nat) (xs : List (Expr α)) :=
  (xs.map fun x => x.time addr + 4).sum

theorem emitRun (addr : α → Nat) (f : α → Bool) (d : Word) (h : ∀ i, d[addr i]? = some (f i))
    (xs : List (Expr α)) (w o : Word) :
    run (emitTime addr xs) (ready (emitAll addr xs ++ w) d o []) =
      ready w d ((xs.map (Expr.eval f)).reverse ++ o) [] := by
  induction xs generalizing o with
  | nil => rfl
  | cons x xs ih =>
    rw [show emitAll addr (x::xs) = (x.bits addr ++ emit) ++ emitAll addr xs from rfl,
      List.append_assoc,List.append_assoc,List.map_cons,List.reverse_cons,List.append_assoc]
    exact join (join (Expr.execute addr f d h x (emit ++ (emitAll addr xs ++ w)) o [])
      (store (emitAll addr xs ++ w) d o [] _)) (ih _)

def stage (addr : α → Nat) (xs : List (Expr α)) := emitAll addr xs ++ barrier
def ticks (addr : α → Nat) (xs : List (Expr α)) (n : Nat) :=
  emitTime addr xs + (n+xs.length+6)

theorem stageRun (addr : α → Nat) (f : α → Bool) (d : Word) (h : ∀ i, d[addr i]? = some (f i))
    (xs : List (Expr α)) (w : Word) :
    run (ticks addr xs d.length) (ready (stage addr xs ++ w) d [] []) =
      ready w (xs.map (Expr.eval f)) [] [] := by
  have a := emitRun addr f d h xs (barrier ++ w) []
  rw [List.append_nil] at a
  have b := replace w d (xs.map (Expr.eval f))
  rw [List.length_map] at b
  rw [stage,List.append_assoc]
  exact join a b

end ATL.Encoding.Listed.Relation.VM
