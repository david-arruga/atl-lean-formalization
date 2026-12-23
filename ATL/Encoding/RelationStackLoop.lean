import ATL.Encoding.RelationStackExtra

/-! A finite, top-tested loop. Both outcomes of the test take one
sweep. Returning from the body reuses the already paid exit step. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {Q R I : Type}

def keepAll : Plan I := fun i => (some i,.keep)

theorem keep_eq (s : Data I) : apply keepAll s = s := rfl

variable (B : Stage Q Unit I) (test : Column I → Bool) (next : R)

def looping : Stage (Unit ⊕ Q) R I where
  start := .inl ()
  input := B.input
  answer
    | .inl _ => none
    | .inr p => B.answer p
  rule
    | .inl _,v => (if test v then .inl (.inr B.start) else .inr next,keepAll)
    | .inr p,v =>
      let z := B.rule p v
      (.inl z.1.swap,z.2)

theorem loop_exit {s} (e : test (column s 0) = false) :
    Transfer (looping B test next) (.inl ()) s 1 next s := by
  refine Transfer.exit (a := keepAll) rfl ?_
  simp [looping,e]

theorem loop_body {p s d u e t} (h : Transfer B p s d () u)
    (tail : Transfer (looping B test next) (.inl ()) u e next t) :
    Transfer (looping B test next) (.inr p) s (d+e) next t := by
  generalize he : () = q at h
  clear he
  induction h with
  | @exit _ _ q a live step =>
    rw [Nat.one_add]
    refine Transfer.more (q := .inl ()) (a := a) live ?_ tail
    simp [looping,step]
  | @more _ _ _ r a _ _ live step _ ih =>
    rw [Nat.succ_add]
    refine Transfer.more (q := .inr r) (a := a) live ?_ (ih tail)
    simp [looping,step]

theorem loop_step {s d u e t} (active : test (column s 0) = true)
    (h : Transfer B B.start s d () u)
    (tail : Transfer (looping B test next) (.inl ()) u e next t) :
    Transfer (looping B test next) (.inl ()) s (d+e+1) next t := by
  refine Transfer.more (q := .inr B.start) (a := keepAll) rfl ?_ (loop_body B test next h tail)
  simp [looping,active]

def hasRow (right : Bool) (v : Column SweepLane) :=
  (v (.inr (if right then 1 else 0))).isSome

theorem has_row (right : Bool) {q : Nat} (xs : Menu (Fin q)) (l a : Word) (n : Nat)
    (y : Position) (r : Nat) (o : Word) :
    hasRow right (column (oriented right ⟨Rows.record xs ++ l,a,n⟩ y r o) 0) = true := by
  have h := Sweep.present xs l
  rw [Physical.top] at h
  have e : (Rows.record xs ++ l)[0]? = (Rows.record xs ++ l).head? := by
    cases (Rows.record xs ++ l) <;> rfl
  rw [← e] at h
  cases right <;> exact h

variable {q r p : Nat} (back : Bool) (X : Table q p) (Y : Table r p) (i : Fin q)

def colLoop (back : Bool) (target : R) :=
  looping (writeAdvance back ()) (hasRow true) target

def chargeCol (j : Fin r) :=
  cellSweeps back X Y (i,j)+(2*(Rows.record (Y.menu j)).length+3)+1

def colSweeps (js : List (Fin r)) := (js.map (chargeCol back X Y i)).sum + 1

def rowPos (l a : Word) : Position := ⟨Rows.record (X.menu i) ++ l,a,i.val⟩

theorem col_run (js : List (Fin r)) (l a b o : Word) (n : Nat) (ok : Sweep.numbered n js) :
    Transfer (colLoop back next) (.inl ())
      (layout (rowPos X i l a) ⟨Sweep.fields Y js,b,n⟩ r o)
      (colSweeps back X Y i js) next
      (layout (rowPos X i l a) ⟨[],Gather.push (Sweep.fields Y js) b,n+js.length⟩ r
        (Gather.push (Sweep.written back X Y i js) o)) := by
  induction js generalizing n b o with
  | nil => exact loop_exit _ _ _ rfl
  | cons j js ih =>
    obtain ⟨rfl,e⟩ := Sweep.head n j js ok
    have tail := ih (Gather.push (Rows.record (Y.menu j)) b)
      (Gather.push (Cell.instruction back X Y (i,j)) o) (j.val+1) e
    have body := write_advance back () X Y (i,j) l (Sweep.fields Y js) a b o
    have live := has_row true (Y.menu j) (Sweep.fields Y js) b j.val (rowPos X i l a) r o
    rw [Sweep.written,List.flatMap_cons,Gather.push_append,Sweep.fields,List.flatMap_cons,
      Gather.push_append,List.length_cons,show j.val+(js.length+1) = j.val+1+js.length by omega]
    rw [show colSweeps back X Y i (j::js) = cellSweeps back X Y (i,j)+
      (2*(Rows.record (Y.menu j)).length+3)+colSweeps back X Y i js+1 by
        rw [colSweeps,List.map_cons,List.sum_cons,chargeCol,colSweeps]; omega]
    exact loop_step _ _ _ live body tail

theorem col_time (js : List (Fin r)) :
    2*colSweeps back X Y i js = Sweep.colTime back X Y i js + 6*js.length+1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have t := cell_time back X Y (i,j)
    unfold colSweeps Sweep.colTime at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      chargeCol,Sweep.cost,Cursor.moveTime]
    omega

end ATL.Encoding.Listed.Relation.StackSweep
