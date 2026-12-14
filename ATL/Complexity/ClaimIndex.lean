import ATL.Complexity.Numbering
import ATL.Complexity.ClaimTruth

/-! Block numbering of the two-player game. Root, Win and Lose precede
the blocks of claims and challenges. The rightmost coordinate varies fastest. -/
namespace ATL.Complexity.ClaimGame
open Circular Numbering

abbrev cellCount (n a : Nat) := (3+a) * (1+n)
abbrev tripleCount (n a : Nat) := cellCount n a * (cellCount n a * cellCount n a)
abbrev claims (n a H : Nat) := (H+1) * (width H * cellCount n a)
abbrev challenges (n a H : Nat) := H * (width H * tripleCount n a)
abbrev stateCount (n a H : Nat) := 3 + (claims n a H + challenges n a H)
abbrev rootCount (n a H : Nat) := width H * ((3+a) * n)

abbrev Three := Unit ⊕ (Unit ⊕ Unit)
def three : Numbering Three 3 := unit.sum (unit.sum unit)

def symbols (a : Nat) : Numbering (Symbol a) (3+a) :=
  (three.sum (fin a)).transport
    (fun s => match s with
    | .blank => .inl (.inl ())
    | .input false => .inl (.inr (.inl ()))
    | .input true => .inl (.inr (.inr ()))
    | .work i => .inr i)
    (fun s => match s with
    | .inl (.inl _) => .blank
    | .inl (.inr (.inl _)) => .input false
    | .inl (.inr (.inr _)) => .input true
    | .inr i => .work i)
    (by rintro (_|(_|_)|_) <;> rfl)
    (by rintro ((_ | (_ | _)) | _) <;> rfl)

def controls (n : Nat) : Numbering (Option (Fin n)) (1+n) :=
  (unit.sum (fin n)).transport
    (fun q => match q with | none => .inl () | some i => .inr i)
    (fun q => match q with | .inl _ => none | .inr i => some i)
    (by intro q; cases q <;> rfl) (by intro q; cases q <;> rfl)

def cells (n a : Nat) : Numbering (Cell n a) (cellCount n a) :=
  ((symbols a).prod (controls n)).transport
    (fun x => (x.symbol,x.control)) (fun p => ⟨p.1,p.2⟩) (fun _ => rfl) (fun _ => rfl)

def triples (n a : Nat) : Numbering (Triple n a) (tripleCount n a) :=
  (cells n a).prod ((cells n a).prod (cells n a))

def branches : Numbering Branch 3 :=
  three.transport
    (fun b => match b with | .left => .inl () | .center => .inr (.inl ()) | .right => .inr (.inr ()))
    (fun x => match x with | .inl _ => .left | .inr (.inl _) => .center | .inr (.inr _) => .right)
    (by intro b; cases b <;> rfl) (by rintro (_|(_|_)) <;> rfl)

variable {n a H : Nat}

abbrev Blocks (n a H : Nat) := Three ⊕
  ((Fin (H+1) × Index H × Cell n a) ⊕ (Fin H × Index H × Triple n a))

private def pack : Node n a H → Blocks n a H
  | .root => .inl (.inl ())
  | .win => .inl (.inr (.inl ()))
  | .lose => .inl (.inr (.inr ()))
  | .claim t i x => .inr (.inl (t,i,x))
  | .challenge t i v => .inr (.inr (t,i,v))

def unpack : Blocks n a H → Node n a H
  | .inl (.inl _) => .root
  | .inl (.inr (.inl _)) => .win
  | .inl (.inr (.inr _)) => .lose
  | .inr (.inl (t,i,x)) => .claim t i x
  | .inr (.inr (t,i,v)) => .challenge t i v

def states (n a H : Nat) : Numbering (Node n a H) (stateCount n a H) :=
  let c := (fin (H+1)).prod ((fin (width H)).prod (cells n a))
  let d := (fin H).prod ((fin (width H)).prod (triples n a))
  (three.sum (c.sum d)).transport pack unpack
    (by intro s; cases s <;> rfl)
    (by rintro ((_ | (_ | _)) | (_ | _)) <;> rfl)

def menu : Node n a H → Nat
  | .root => rootCount n a H
  | .claim .. => tripleCount n a
  | .challenge .. => 3
  | .win | .lose => 1

def choices : (s : Node n a H) → Numbering (Choice s) (menu s)
  | .root => (fin (width H)).prod ((symbols a).prod (fin n))
  | .claim .. => triples n a
  | .challenge .. => branches
  | .win | .lose => unit

def moves (s : Node n a H) (p : Fin 2) := if p = owner s then menu s else 1

def actions (s : Node n a H) (p : Fin 2) :
    Numbering (p = owner s → Choice s) (moves s p) := by
  unfold moves
  split
  next h =>
    exact (choices s).transport (fun f => f h) (fun v _ => v)
      (fun _ => funext fun _ => rfl) (fun _ => rfl)
  next h =>
    exact unit.transport (fun _ => ()) (fun _ e => (h e).elim)
      (fun _ => funext fun e => (h e).elim) (fun _ => rfl)

end ATL.Complexity.ClaimGame
