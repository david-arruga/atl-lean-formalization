import ATL.Complexity.ATSPrintIndexCompact

/-! Flatten the retained table into one forward traversal. All
escaping has constant depth. The only variable-size item inside
the innermost loop is a run of sixteen ones per unary address mark.
Zero addresses, repeated destinations and empty lists remain distinct. -/
namespace ATL.Complexity.ATSPrintIndex.Flat
open Encoding

def raise : Nat → Word → Word
  | 0, w => w
  | n+1, w => raise n (Frame.payload w)

theorem raise_append (n : Nat) (u v : Word) :
    raise n (u ++ v) = raise n u ++ raise n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [raise,raise,raise,show Frame.payload (u ++ v) = Frame.payload u ++ Frame.payload v
      from List.flatMap_append,ih]

theorem raise_nil (n : Nat) : raise n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem raise_stream {α : Type} (n : Nat) (wire : α → Word) (xs : List α) :
    raise n (Frame.stream wire xs) =
      xs.flatMap (fun a => raise (n+1) (wire a) ++ raise n [false]) := by
  induction xs with
  | nil => exact raise_nil n
  | cons a xs ih =>
    have h : Frame.stream wire (a :: xs) =
        (Frame.payload (wire a) ++ [false]) ++ Frame.stream wire xs := List.flatMap_cons
    rw [h,raise_append,raise_append,ih,List.flatMap_cons]
    rfl

theorem dense (i : Nat) : raise 4 (unary i) = unary (16*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have p : unary (i+1) = unary i ++ [true] := by
      unfold unary
      rw [← List.replicate_append_replicate]; rfl
    rw [p,raise_append,ih,Nat.mul_succ]
    unfold unary
    rw [← List.replicate_append_replicate]; rfl

def label (b : Bool) : Word := [true,true,b,true]
def sep : Word := [false,true]
def lastAction : Word := false :: unary 3
def lastAddress : Word := false :: unary 7

theorem raise_labels (w : Word) : raise 1 (Prefix.labels w) = w.flatMap label := by
  induction w with
  | nil => rfl
  | cons b w h =>
    have e : Prefix.labels (b :: w) = [true,b] ++ Prefix.labels w := rfl
    rw [e,raise_append,h,List.flatMap_cons]
    rfl

variable {N k p : Nat}

def address (i : Fin N) := unary (16*i.val) ++ lastAddress
def action (xs : List (Fin N)) := xs.flatMap address ++ lastAction
def player (xs : List (List (Fin N))) := xs.flatMap action ++ sep
def row (x : Listed.Row k p N) :=
  x.labels.toList.flatMap label ++ (sep ++
    ((List.finRange k).flatMap (fun j => player (x.moves j)) ++ [false]))
def table (f : Fin N → Listed.Row k p N) :=
  false :: (List.finRange N).flatMap (fun i => row (f i))

theorem addresses (xs : List (Fin N)) :
    raise 3 (proposalInput xs) = xs.flatMap address := by
  rw [proposalInput,raise_stream]
  simp only [number,Nat.reduceAdd,dense]
  rfl

theorem actions (xs : List (List (Fin N))) :
    raise 2 (menuInput xs) = xs.flatMap action := by
  rw [menuInput,raise_stream]
  simp only [Nat.reduceAdd,addresses]
  rfl

theorem agents (x : Listed.Row k p N) : raise 1 (rowInput x) ++ [false] = row x := by
  rw [rowInput,Prefix.input,raise_append,raise_labels]
  have h (u : Word) : raise 1 (false :: u) = sep ++ raise 1 u := rfl
  rw [h,raise_stream,List.flatMap_map]
  simp only [Nat.reduceAdd,actions,List.append_assoc]
  rfl

/-- Production order is ordinal for both states and agents and the
stored order for actions and destinations. No sorting or reversal
of a sublist is part of the representation. -/
theorem streaming (f : Fin N → Listed.Row k p N) : tableInput f = table f := by
  have h := raise_stream 0 rowInput ((List.finRange N).map f)
  rw [List.flatMap_map] at h
  change false :: raise 0 (Frame.stream rowInput ((List.finRange N).map f)) = _
  rw [h]
  simp only [Nat.reduceAdd,show raise 0 [false] = [false] from rfl,agents]
  rfl

theorem compact (root : Fin N) (f : Fin N → Listed.Row k p N) (steps : Nat) :
    Final.compact root f steps .table = table f := streaming f

end ATL.Complexity.ATSPrintIndex.Flat
