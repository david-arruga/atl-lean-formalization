import ATL.Encoding.RelationStackCell

/-! A common twenty-lane layout for a sweep. Two cursors each have
unread rows, a reversed log and a terminated unary index. Routing
into the script costs a sweep. The charged exit restores the layout. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

abbrev Extra := Fin 5
abbrev SweepLane := Port ⊕ Extra

def five {α : Type} (a b c d e : α) (i : Extra) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem sweep_ext {s t : Data SweepLane}
    (a : unpack (fun i => s (.inl i)) = unpack (fun i => t (.inl i)))
    (b : (s (.inr 0),s (.inr 1),s (.inr 2),s (.inr 3),s (.inr 4)) =
      (t (.inr 0),t (.inr 1),t (.inr 2),t (.inr 3),t (.inr 4))) : s = t := by
  funext k
  cases k with
  | inl i =>
    have h := congrArg pack a
    rw [pack_unpack,pack_unpack] at h
    exact congrFun h i
  | inr i =>
    simp only [Prod.mk.injEq] at b
    obtain ⟨i,h⟩ := i
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    · exact b.1
    · exact b.2.1
    · exact b.2.2.1
    · exact b.2.2.2.1
    · exact b.2.2.2.2

structure Position where
  rows : Word
  log : Word
  index : Nat

def layout (x y : Position) (r : Nat) (o : Word) : Data SweepLane :=
  joinData (pointData r x.index y.index o) (five x.rows y.rows x.log y.log [])

def cursorData (x y : Position) (r : Nat) (o : Word) :=
  joinData (pack (Cursor.atRow x.rows x.log x.index))
    (five y.rows y.log (putHeader y.index []) (AddressWriter.ones r) o)

def route {I : Type} (f : I → Option I) : Plan I := fun i => (f i,.keep)

def enterCursor (right : Bool) : Plan SweepLane :=
  let v : SweepLane := .inr (if right then 1 else 0)
  let a : SweepLane := .inr (if right then 3 else 2)
  let n : SweepLane := .inl (if right then 2 else 1)
  route fun
    | .inl i => match i.val with
      | 0 => some a
      | 1 => some v
      | 11 => some n
      | _ => none
    | .inr j => some (five (.inr (if right then 0 else 1)) (.inr (if right then 2 else 3))
        (.inl (if right then 1 else 2)) (.inl 3) (.inl 14) j)

def leaveCursor (right : Bool) : Plan SweepLane :=
  route fun
    | .inl i => match i.val with
      | 1 => some (if right then .inr 2 else .inl 11)
      | 2 => some (if right then .inl 11 else .inr 2)
      | 3 => some (.inr 3)
      | 14 => some (.inr 4)
      | _ => none
    | .inr j => if right then
        five (some (.inr 0)) (some (.inl 1)) (some (.inr 1)) (some (.inl 0)) none j
      else five (some (.inl 1)) (some (.inr 0)) (some (.inl 0)) (some (.inr 1)) none j

def oriented (right : Bool) (x y : Position) (r : Nat) (o : Word) :=
  if right then layout y x r o else layout x y r o

theorem enter_eq (right : Bool) (x y : Position) (r : Nat) (o : Word) :
    apply (enterCursor right) (oriented right x y r o) = cursorData x y r o := by
  cases right <;> exact sweep_ext rfl rfl

theorem leave_eq (right : Bool) (x y : Position) (r : Nat) (o : Word) :
    apply (leaveCursor right) (cursorData x y r o) = oriented right x y r o := by
  cases right <;> exact sweep_ext rfl rfl

variable {R : Type}

def hop (q : R) (a : Plan SweepLane) : Stage Unit R SweepLane where
  start := ()
  input _ := blank
  answer _ := none
  rule _ _ := (.inr q,a)

def cursorStage (right : Bool) (c : Script.Cmd) (next : R) :=
  splice (hop (entryPC c) (enterCursor right)) (framedStage c next (leaveCursor right))

variable (right : Bool) (next : R) (y : Position) (r : Nat) (o : Word)

theorem cursor_run {c : Script.Cmd} {x z : Position} {d : Nat}
    (h : Script.Runs c (Cursor.atRow x.rows x.log x.index)
      (Cursor.atRow z.rows z.log z.index) d) :
    Transfer (cursorStage right c next) (cursorStage right c next).start
      (oriented right x y r o) (d+3) next (oriented right z y r o) := by
  have g : Transfer (hop (entryPC c) (enterCursor right)) () (oriented right x y r o) 1
      (entryPC c) (cursorData x y r o) := by
    rw [← enter_eq right x y]
    exact .exit rfl rfl
  have f := framed_script h next (leaveCursor right)
    (five y.rows y.log (putHeader y.index []) (AddressWriter.ones r) o)
  rw [← leave_eq right z y,show d+3 = 1+(d+2) by omega]
  exact splice_run _ _ g f

theorem advance_run {q : Nat} (xs : List (List (Fin q))) (l a : Word) (n : Nat) :
    let D := cursorStage right Cursor.move next
    Transfer D D.start (oriented right ⟨Rows.record xs ++ l,a,n⟩ y r o)
      (2*(Rows.record xs).length+3) next
      (oriented right ⟨l,Gather.push (Rows.record xs) a,n+1⟩ y r o) :=
  cursor_run right next y r o (Cursor.advance l a n xs)

theorem rewind_run (l a : Word) (n : Nat) :
    let D := cursorStage right Cursor.rewind next
    Transfer D D.start (oriented right ⟨l,a,n⟩ y r o)
      (2*a.length+1+(2*n+1)+3) next
      (oriented right ⟨Gather.push a l,[],0⟩ y r o) :=
  cursor_run right next y r o (Cursor.restore l a n)

end ATL.Encoding.Listed.Relation.StackSweep
