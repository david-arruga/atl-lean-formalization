import ATL.Complexity.Numbering
import ATL.Complexity.TapeView

/-! A finite left-to-right pass, one fresh column, and a right-to-left
pass. Only the control at the left boundary may halt. The first flag
is stored on the tape during the outward pass, including on empty input. -/
namespace ATL.Complexity.DoubleSweep
open TapeView TickPath
variable {Q X Y : Type} {q x y : Nat}

structure Program (Q X Y : Type) where
  start : Q
  answer : Q → Option Bool
  input : Bool → X
  send : Q → X → Q × Y
  edge : Q → Q × Y
  back : Q → Y → Q × X

structure Pending (Q X Y : Type) where
  state : Q
  mark : Y
  suffix : List X

variable (P : Program Q X Y)

def close (s : Pending Q X Y) : Q × List X :=
  let v := P.back s.state s.mark
  (v.1,v.2 :: s.suffix)

def sweep (p : Q) : List X → Pending Q X Y
  | [] => ⟨(P.edge p).1,(P.edge p).2,[]⟩
  | a :: xs =>
    let v := P.send p a
    let r := close P (sweep v.1 xs)
    ⟨r.1,v.2,r.2⟩

def step (p : Q) (xs : List X) := close P (sweep P p xs)

theorem length (p : Q) (xs : List X) : (step P p xs).2.length = xs.length + 1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    change ((step P (P.send p a).1 xs).2.length + 1) = _
    rw [ih,List.length_cons]

structure Codes (Q X Y : Type) (q x y : Nat) where
  control : Numbering Q q
  column : Numbering X x
  mark : Numbering Y y

variable (C : Codes Q X Y q x y)
abbrev Phase (Q : Type) := Q ⊕ Q ⊕ Q
abbrev Letter (X Y : Type) := X ⊕ Y ⊕ Y

def phases := C.control.sum (C.control.sum C.control)
def letters := C.column.sum (C.mark.sum C.mark)
def out (first : Bool) (p : Q) : Phase Q := if first then .inl p else .inr (.inl p)
def ret (p : Q) : Phase Q := .inr (.inr p)
def tag (first : Bool) (v : Y) : Letter X Y := if first then .inr (.inl v) else .inr (.inr v)
def sym (v : Letter X Y) : Symbol (x+(y+y)) := .work ((letters C).encode v)

def read : Symbol (x+(y+y)) → Option (Letter X Y)
  | .blank => none
  | .input b => some (.inl (P.input b))
  | .work i => some ((letters C).decode i)

def answer : Phase Q → Option Bool
  | .inl p => P.answer p
  | .inr _ => none

def forward (first : Bool) (p : Q) : Option (Letter X Y) → Phase Q × Letter X Y × Motion
  | some (.inl a) =>
    let v := P.send p a
    (out false v.1,tag first v.2,.right)
  | _ =>
    let v := P.edge p
    (ret v.1,tag first v.2,.stay)

def backward (p : Q) (first : Bool) (v : Y) : Phase Q × Letter X Y × Motion :=
  let z := P.back p v
  (if first then out true z.1 else ret z.1,.inl z.2,if first then .stay else .left)

def command : Phase Q → Option (Letter X Y) → Phase Q × Letter X Y × Motion
  | .inl p,a => forward P true p a
  | .inr (.inl p),a => forward P false p a
  | .inr (.inr p),some (.inr (.inl v)) => backward P p true v
  | .inr (.inr p),some (.inr (.inr v)) => backward P p false v
  | .inr (.inr p),_ => forward P true p none

def machine : Machine (q+(q+q)) (x+(y+y)) where
  start := (phases C).encode (out true P.start)
  answer i := answer P ((phases C).decode i)
  transition i a :=
    let z := command P ((phases C).decode i) (read P C a)
    ⟨(phases C).encode z.1,sym C z.2.1,z.2.2⟩

theorem live (p : Phase Q) :
    (machine P C).answer ((phases C).encode p) = answer P p := by
  simp only [machine,Numbering.decode_encode]

theorem tick (p : Phase Q) (s : Symbol (x+(y+y))) :
    let z := command P p (read P C s)
    (machine P C).transition ((phases C).encode p) s =
      ⟨(phases C).encode z.1,sym C z.2.1,z.2.2⟩ := by
  simp only [machine,Numbering.decode_encode]

theorem read_sym (v : Letter X Y) : read P C (sym C v) = some v := by
  simp [read,sym]

end ATL.Complexity.DoubleSweep
