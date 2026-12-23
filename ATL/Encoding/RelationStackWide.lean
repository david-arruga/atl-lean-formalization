import ATL.Encoding.RelationStackCursor

/-! Extend a seventeen-lane stage to the sweep layout. The three
new lanes are not readable by the embedded stage. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def includeCell : CellLane → SweepLane
  | .inl i => .inl i
  | .inr b => .inr (if b then 1 else 0)

def reserve {α : Type} (s : CellLane → α) (a b c : α) : SweepLane → α
  | .inl i => s (.inl i)
  | .inr j => five (s (.inr false)) (s (.inr true)) a b c j

theorem included {α : Type} (s : CellLane → α) (a b c : α) :
    (fun i => reserve s a b c (includeCell i)) = s := by
  funext i
  cases i with
  | inl => rfl
  | inr j => cases j <;> rfl

def expandPlan (p : Plan CellLane) : Plan SweepLane :=
  reserve (fun i => ((p i).1.map includeCell,(p i).2))
    (some (.inr 2),.keep) (some (.inr 3),.keep) (some (.inr 4),.keep)

theorem expand_eq (p : Plan CellLane) (s : Data CellLane) (a b c : Word) :
    apply (expandPlan p) (reserve s a b c) = reserve (apply p s) a b c := by
  have onCell (i : CellLane) :
      apply (expandPlan p) (reserve s a b c) (includeCell i) = apply p s i := by
    have e : expandPlan p (includeCell i) = ((p i).1.map includeCell,(p i).2) :=
      congrFun (included _ _ _ _) i
    unfold apply source
    rw [e]
    cases (p i).1 with
    | none => rfl
    | some j =>
      change Stack.update _ (reserve s a b c (includeCell j)) = _
      rw [show reserve s a b c (includeCell j) = s j from congrFun (included s a b c) j]
  apply sweep_ext
  · exact congrArg unpack (funext fun i => onCell (.inl i))
  · have f := onCell (.inr false)
    have g := onCell (.inr true)
    simp only [includeCell,Bool.false_eq_true,if_false,if_true] at f g
    rw [f,g]
    rfl

variable {Q R : Type} (A : Stage Q R CellLane)

def expand : Stage Q R SweepLane where
  start := A.start
  input b := reserve (A.input b) none none none
  answer := A.answer
  rule p v :=
    let z := A.rule p (fun i => v (includeCell i))
    (z.1,expandPlan z.2)

theorem expand_transfer {p s d q t} (h : Transfer A p s d q t) (a b c : Word) :
    Transfer (expand A) p (reserve s a b c) d q (reserve t a b c) := by
  have heads (v : Data CellLane) :
      (fun i => column (reserve v a b c) 0 (includeCell i)) = column v 0 := by
    funext i
    exact congrArg (fun w : Word => w[0]?) (congrFun (included v a b c) i)
  induction h with
  | exit live step =>
    rw [← expand_eq]
    refine Transfer.exit live ?_
    simp only [expand,heads,step]
  | @more _ _ _ r v _ _ live step _ ih =>
    refine Transfer.more (q := r) (a := expandPlan v) live ?_ ?_
    · simp only [expand,heads,step]
    · rw [expand_eq]
      exact ih

variable {q r p : Nat} (back : Bool) (next : R)
  (X : Table q p) (Y : Table r p) (i : Key q r) (l h a b o : Word)

def atCell :=
  layout ⟨Rows.record (X.menu i.1) ++ l,a,i.1.val⟩
    ⟨Rows.record (Y.menu i.2) ++ h,b,i.2.val⟩ r o

theorem reserve_cell :
    reserve (cellData X Y i l h o) a b [] = atCell X Y i l h a b o :=
  sweep_ext rfl rfl

theorem wide_cell :
    let D := expand (cellStage back next)
    Transfer D D.start (atCell X Y i l h a b o) (cellSweeps back X Y i) next
      (atCell X Y i l h a b (Gather.push (Cell.instruction back X Y i) o)) := by
  have g := expand_transfer _ (cell_transfer back next X Y i l h o) a b []
  rw [reserve_cell,reserve_cell] at g
  exact g

def writeAdvance :=
  let D := cursorStage true Cursor.move next
  splice (expand (cellStage back D.start)) D

theorem write_advance :
    let D := writeAdvance back next
    Transfer D D.start (atCell X Y i l h a b o)
      (cellSweeps back X Y i+(2*(Rows.record (Y.menu i.2)).length+3)) next
      (layout ⟨Rows.record (X.menu i.1) ++ l,a,i.1.val⟩
        ⟨h,Gather.push (Rows.record (Y.menu i.2)) b,i.2.val+1⟩ r
        (Gather.push (Cell.instruction back X Y i) o)) := by
  let D := cursorStage true Cursor.move next
  have g := wide_cell back D.start X Y i l h a b o
  have f := advance_run true next ⟨Rows.record (X.menu i.1) ++ l,a,i.1.val⟩ r
    (Gather.push (Cell.instruction back X Y i) o) (Y.menu i.2) h b i.2.val
  exact splice_run _ _ g f

end ATL.Encoding.Listed.Relation.StackSweep
