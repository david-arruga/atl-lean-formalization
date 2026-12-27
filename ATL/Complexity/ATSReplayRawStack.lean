import ATL.Complexity.ATSReplayRaw
import ATL.Complexity.ATSReplayPath
import ATL.Complexity.ATSStackListing

/-! A fixed finite stack program for the raw oracle packet. The input
track becomes the witness suffix. The only other outputs are the word,
the relevant reply prefix and a unary clock. All tests are on stack
tops or the finite control. Empty and nonempty stacks encode zero and
positive unary counters. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack

inductive Track where
  | cert | word | prior | fuel | tmp | count | base | back | left | right
  deriving DecidableEq

inductive Phase where
  | boot | header | take | flip | scale | push | pull | transfer
  | mask | skip | answers | reverse | accept | reject
  deriving DecidableEq

instance : Listing Track where
  data := [.cert,.word,.prior,.fuel,.tmp,.count,.base,.back,.left,.right]
  mem k := by cases k <;> simp

instance : Listing Phase where
  data := [.boot,.header,.take,.flip,.scale,.push,.pull,.transfer,
    .mask,.skip,.answers,.reverse,.accept,.reject]
  mem k := by cases k <;> simp

abbrev Control (d : Nat) := Phase × Fin (d+1)
abbrev Frame (d : Nat) := ATSStack.State (Control d) Track Bool
variable {d : Nat}

def prev (r : Fin (d+1)) : Fin (d+1) := ⟨r.val-1,by omega⟩

/-- Each column edit touches at most the top letter of each stack.
A multiplication round transfers the base out and back once per
unit of the left factor. Only the last round also copies that factor
to the fuel stack. -/
def cmd (q : Control d) (c : Column Track Bool) : Control d × Edits Track Bool :=
  let go (p : Phase) (e : Edits Track Bool := fun _ => .stay) := ((p,q.2),e)
  let bit := Op.push true
  match q.1 with
  | .boot => go .header fun | .base | .left => bit | _ => .stay
  | .header =>
    match c .cert with
    | none => go .reject
    | some true => go .header fun | .cert => .pop | .base | .count => bit | _ => .stay
    | some false => go .take fun | .cert => .pop | .base => bit | _ => .stay
  | .take =>
    match c .count, c .cert with
    | none, _ => go .flip
    | some _, none => go .reject
    | some _, some b => go .take fun
      | .count | .cert => .pop | .tmp => .push b | _ => .stay
  | .flip =>
    match c .tmp with
    | none => go .scale
    | some b => go .flip fun | .tmp => .pop | .word => .push b | _ => .stay
  | .scale =>
    match c .left with
    | none => go (if q.2.val = 0 then .mask else .transfer)
    | some _ => go .push fun
      | .left => .pop | .fuel => if q.2.val = 0 then bit else .stay | _ => .stay
  | .push =>
    match c .base with
    | none => go .pull
    | some _ => go .push fun | .base => .pop | .back | .right => bit | _ => .stay
  | .pull =>
    match c .back with
    | none => go .scale
    | some _ => go .pull fun | .back => .pop | .base => bit | _ => .stay
  | .transfer =>
    match c .right with
    | none => ((.scale,prev q.2),fun _ => .stay)
    | some _ => go .transfer fun | .right => .pop | .left => bit | _ => .stay
  | .mask | .skip =>
    match c .right, c .cert with
    | none, _ => go (if q.1 = .mask then .reject else .answers)
    | some _, none => go .reject
    | some _, some b =>
      if q.1 = .mask ∧ b = true then
        go .mask fun | .cert | .right => .pop | .left | .count => bit | _ => .stay
      else go .skip fun | .cert | .right => .pop | .left => bit | _ => .stay
  | .answers =>
    match c .left, c .cert with
    | none, _ => go .reverse
    | some _, none => go .reject
    | some _, some b =>
      match c .count with
      | none => go .answers fun | .cert | .left => .pop | _ => .stay
      | some _ => go .answers fun
        | .cert | .left | .count => .pop | .tmp => .push b | _ => .stay
  | .reverse =>
    match c .tmp with
    | none => go .accept
    | some b => go .reverse fun | .tmp => .pop | .prior => .push b | _ => .stay
  | .accept | .reject => go q.1

def program (d : Nat) : Program (Control d) Track Bool where
  start := (.boot,Fin.last d)
  answer q := match q.1 with | .accept => some true | .reject => some false | _ => none
  instruction := cmd
  input k := match k with | .cert => some id | _ => none

/-- The arithmetic values in this proof notation are lengths of
unary stacks. They do not occur as data in the transition table. -/
structure Mem where
  cert : Word := []
  word : Word := []
  prior : Word := []
  tmp : Word := []
  fuel : Nat := 0
  count : Nat := 0
  base : Nat := 0
  back : Nat := 0
  left : Nat := 0
  right : Nat := 0

def Mem.view (m : Mem) : Stacks Track Bool
  | .cert => m.cert
  | .word => m.word
  | .prior => m.prior
  | .tmp => m.tmp
  | .fuel => List.replicate m.fuel true
  | .count => List.replicate m.count true
  | .base => List.replicate m.base true
  | .back => List.replicate m.back true
  | .left => List.replicate m.left true
  | .right => List.replicate m.right true

def atPhase (r : Fin (d+1)) (p : Phase) (m : Mem) : Frame d :=
  ⟨(p,r),m.view⟩

theorem same {x y : Frame d} (h : x.control = y.control)
    (e : ∀ k, x.stacks k = y.stacks k) : x = y := by
  cases x; cases y
  simp only [ATSStack.State.mk.injEq]
  exact ⟨h,funext e⟩

def Output (v : Option Packet) (y : Frame d) : Prop :=
  match v with
  | none => (program d).answer y.control = some false
  | some x => (program d).answer y.control = some true ∧ y.stacks .word = x.word ∧
      y.stacks .prior = x.prior ∧ y.stacks .cert = x.cert ∧
      y.stacks .fuel = List.replicate ((x.word.length+2)^d) true

def Done (x : Frame d) (b : Nat) (v : Option Packet) : Prop :=
  ∃ y, (program d).Path x b y ∧ Output v y

theorem Done.before {x y : Frame d} {b c a : Nat} {v : Option Packet}
    (h : Done y b v) (p : (program d).Path x c y) (l : c+b ≤ a) : Done x a v := by
  obtain ⟨z,t,o⟩ := h
  exact ⟨z,(p.trans t).mono l,o⟩

theorem Done.step {x y : Frame d} {b a : Nat} {v : Option Packet}
    (h : Done y b v) (p : (program d).tick x = y) (l : 1+b ≤ a) : Done x a v :=
  h.before (.step p) l

theorem reject {x : Frame d} {b : Nat} (h : 1 ≤ b)
    (e : ((program d).tick x).control.1 = .reject) : Done x b none := by
  refine ⟨_,(Program.Path.step rfl).mono h,?_⟩
  change (match ((program d).tick x).control.1 with
    | .accept => some true | .reject => some false | _ => none) = some false
  rw [e]

end ATL.Complexity.ATSOracleTape.Raw
