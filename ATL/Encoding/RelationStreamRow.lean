import ATL.Encoding.RelationStreams

namespace ATL.Encoding.Listed.Relation.VM.Streams
open Forward Stack MenuControl
variable {k p q : Nat}

def atRow (s : Saved) (i f m l : Word) (p k d : Nat) : Local.State PC :=
  {frame s (Feed.st .labels i f m [] [] l 0 p k d 0 0 0 0) with pc := .next}

def atDest (s : Saved) (i f m l : Word) (p k d n : Nat) :=
  frame s (Feed.st .dest i f m [] [] l 0 p k d 0 n 0 0)

def dest (x : GameRow k p q) := (tableBlock q x.menus).bits x.next
def menu (x : GameRow k p q) := input x.menus
def label (x : GameRow k p q) := x.labels.toList

def before (x : GameRow k p q) :=
  Feed.headerTime p (indexWidth q) + (Feed.menuTime x.menus (indexWidth q) + (k+1))

theorem readPrefix (s : Saved) (x : GameRow k p q) (i f m l : Word) :
    Local.run prog (before x)
      (frame s (Feed.st .labels (x.bits ++ i) f m [] [] l 0 p k (indexWidth q) 0 0 0 0)) =
    atDest s (dest x ++ i) f (push (menu x) m) (push (label x) l) p k (indexWidth q)
      (dest x).length := by
  let d := indexWidth q
  have g : Feed.run (before x)
      (Feed.st .labels (x.bits ++ i) f m [] [] l 0 p k d 0 0 0 0) =
      Feed.st .dest (dest x ++ i) f (push (menu x) m) [] [] (push (label x) l)
        0 p k d 0 (dest x).length 0 0 := by
    have a := Feed.begin_row (menu x ++ (dest x ++ i)) f m [] [] l 0 k d x.labels.toList
    rw [Vector.length_toList] at a
    have h : (dest x).length = entries x.menus*d := tableBlock_length ..
    rw [before,Feed.add,GameRow.bits,List.append_assoc,List.append_assoc]
    erw [a,Feed.add,Feed.players,Nat.zero_add,Feed.reset,Nat.zero_add,Nat.mul_comm d,h]
    rfl
  have z := project s (Feed.st .labels (x.bits ++ i) f m [] [] l 0 p k d 0 0 0 0) (by rfl) (before x) (by rw [g]; rfl)
  rw [g] at z
  exact z

theorem finish (s : Saved) (v i f m l : Word) (p k d : Nat) :
    Local.run prog (v.length+1) (atDest s (v ++ i) f m l p k d v.length) =
      atRow s i (push v f) m l p k d := by
  induction v generalizing f with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    exact ih (b::f)

def rowTime (x : GameRow k p q) := before x + ((dest x).length+1) + 1

theorem row (s : Saved) (x : GameRow k p q) (i f m l : Word) :
    Local.run prog (rowTime x)
      (atRow {s with rows := true::s.rows} (x.bits ++ i) f m l p k (indexWidth q)) =
    atRow s i (push (dest x) f) (push (menu x) m) (push (label x) l) p k (indexWidth q) := by
  rw [rowTime,Local.run,Local.add]
  have g := readPrefix s x i f m l
  exact (congrArg (Local.run prog ((dest x).length+1)) g).trans (finish ..)

theorem rowBound (x : GameRow k p q) :
    rowTime x ≤ (11*k+6)*x.bits.length + 8 := by
  have g := Feed.cost x.menus (indexWidth q) (indexWidth_pos q)
  rw [Nat.mul_comm (indexWidth q)] at g
  have e : (dest x).length = entries x.menus*indexWidth q := tableBlock_length ..
  have m : (dest x).length ≤ x.size := by rw [e,GameRow.size]; omega
  have d : indexWidth q ≤ (dest x).length := by
    rw [e]
    exact Nat.le_mul_of_pos_left _ (entries_pos _)
  have f : k ≤ x.size := Nat.le_trans (RowMachine.players _) (Layer.input_le x)
  have h : p ≤ x.size := by rw [GameRow.size]; omega
  have := Nat.mul_le_mul_left (11*k) m
  rw [← e] at g
  rw [rowTime,before,Feed.headerTime,Nat.add_mul,GameRow.bits_length]
  omega

end ATL.Encoding.Listed.Relation.VM.Streams
