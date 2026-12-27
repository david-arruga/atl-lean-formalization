import ATL.Complexity.ATSPrintIndex

/-! A list constructor for stack writers. Each input record is
escaped, using the pair b,1 for one bit and 0 as a record delimiter.
The first pass reverses the stream. Reading the reversed framing
restores the stream and presents each original body to the child
writer, last record first. This makes prefixing preserve list order.
One extra unary counter provides the final length header. -/
namespace ATL.Complexity.ATSPrintIndex.Frame
open Encoding ATSStack

structure Ports (K : Type) where
  src : K
  dst : K
  ne : src ≠ dst

variable {Q K : Type} [DecidableEq K]

def Ports.load (R : Ports K) (B : Stacks K Bool) (w t : Word) : Stacks K Bool :=
  fun k => if k = R.src then w else if k = R.dst then t else B k

def Writes (P : Program Q K Bool) (R : Ports K) (B : Stacks K Bool)
    (w out : Word) (cost : Nat) :=
  ∀ tail, ∃ q, P.answer q = some true ∧
    P.Path ⟨P.start,R.load B w tail⟩ cost ⟨q,R.load B w (out ++ tail)⟩

abbrev Track (K : Type) := K ⊕ Fin 3

def Ports.up (R : Ports K) : Ports (Track K) :=
  ⟨.inr 0,.inl R.dst,by simp⟩

inductive Mode (Q : Type) where
  | flip | next | tag | bit | call (q : Q) | clear | header | done (b : Bool)

instance [Listing Q] : Listing (Mode Q) where
  data := [.flip,.next,.tag,.bit,.clear,.header,.done true,.done false] ++
    (Listing.data (A := Q)).map Mode.call
  mem q := by
    cases q with
    | done b => cases b <;> simp
    | call c => exact List.mem_append_right _ (List.mem_map.mpr ⟨c,Listing.mem _,rfl⟩)
    | _ => simp

def extras {A : Type} (body : K → A) (a b c : A) : Track K → A
  | .inl k => body k
  | .inr i => if i.val = 0 then a else if i.val = 1 then b else c

def Ports.base (R : Ports K) (B : Stacks K Bool) : Stacks (Track K) Bool :=
  extras (R.load B [] []) [] [] []

def changeAt (k : K) (op : Op Bool) : Edits K Bool := fun i =>
  if i = k then op else .stay

private def action (m : Mode Q) (body : Edits K Bool := fun _ => .stay)
    (src : Op Bool := .stay) (pending : Op Bool := .stay) (count : Op Bool := .stay) :
    Mode Q × Edits (Track K) Bool := (m,extras body src pending count)

variable (P : Program Q K Bool) (R : Ports K)

def instruction (m : Mode Q) (col : Column (Track K) Bool) :
    Mode Q × Edits (Track K) Bool :=
  match m with
  | .flip =>
    match col (.inr 0) with
    | some b => action .flip (src := .pop) (pending := .push b)
    | none => action .next
  | .next =>
    match col (.inr 1) with
    | none => action .header (changeAt R.dst (.push false))
    | some false => action .tag (src := .push false) (pending := .pop)
    | some true => action (.done false)
  | .tag =>
    match col (.inr 1) with
    | some true => action .bit (src := .push true) (pending := .pop)
    | _ => action (.call P.start)
  | .bit =>
    match col (.inr 1) with
    | none => action (.done false)
    | some b => action .tag (changeAt R.src (.push b)) (src := .push b) (pending := .pop)
  | .call q =>
    match P.answer q with
    | none =>
      let a := P.instruction q (fun k => col (.inl k))
      action (.call a.1) a.2
    | some true => action .clear (count := .push true)
    | some false => action (.done false)
  | .clear =>
    if (col (.inl R.src)).isSome then action .clear (changeAt R.src .pop) else action .next
  | .header =>
    if (col (.inr 2)).isSome then action .header (changeAt R.dst (.push true)) (count := .pop)
    else action (.done true)
  | .done b => action (.done b)

def wrap : Program (Mode Q) (Track K) Bool where
  start := .flip
  answer := fun | .done b => some b | _ => none
  instruction := instruction P R
  input := fun _ => none

def frame (w : Word) : Word := w.flatMap (fun b => [b,true]) ++ [false]

def stream {α : Type} (wire : α → Word) (xs : List α) := xs.flatMap (fun a => frame (wire a))

theorem frame_length (w : Word) : (frame w).length = 2*w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w h =>
    have u : frame (b :: w) = b :: true :: frame w := rfl
    rw [u,List.length_cons,List.length_cons,List.length_cons,h]
    omega

end ATL.Complexity.ATSPrintIndex.Frame
