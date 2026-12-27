import ATL.Complexity.ATSReplayPath
import ATL.Complexity.ATSStackListing

/-! Physical dimension calculation. The sequential branch iterates over
the round count. In both branches a complete sweep adds eight per
clause before restoring the original clause counter. -/
namespace ATL.Complexity.ATSPrintSizes
open ATSStack

inductive Input where
  | m | n | p
  deriving DecidableEq

inductive Track where
  | width | pred | count | one | two | clauses | aux | rounds
  deriving DecidableEq

inductive Control where
  | init | boot | outer | pad | inner
  | a | b | c | d | e | f | g | back | done
  deriving DecidableEq

instance : Listing Input where
  data := [.m,.n,.p]
  mem i := by cases i <;> simp

instance : Listing Track where
  data := [.width,.pred,.count,.one,.two,.clauses,.aux,.rounds]
  mem i := by cases i <;> simp

instance : Listing Control where
  data := [.init,.boot,.outer,.pad,.inner,.a,.b,.c,.d,.e,.f,.g,.back,.done]
  mem i := by cases i <;> simp

def source (seq : Bool) : Track → Option Input
  | .width | .pred => some .m
  | .clauses => some .n
  | .count | .rounds => if seq then some .p else none
  | _ => none

def inc : Edits Track Bool
  | .count => .push true
  | _ => .stay

def command (seq : Bool) (x : Column Track Bool) : Control → Control × Edits Track Bool
  | .init => (.boot,fun
    | .width | .one | .two => .push true
    | _ => .stay)
  | .boot => (if seq then .outer else .inner,fun
    | .two => .push true
    | .count => if seq then .stay else .push true
    | _ => .stay)
  | .outer => if (x .rounds).isSome then (.pad,fun
    | .rounds => .pop
    | .width | .pred | .count => .push true
    | _ => .stay) else (.done,fun _ => .stay)
  | .pad => (.inner,inc)
  | .inner => if (x .clauses).isSome then (.a,fun
    | .clauses => .pop
    | .aux | .count => .push true
    | _ => .stay) else (.back,fun _ => .stay)
  | .a => (.b,inc)
  | .b => (.c,inc)
  | .c => (.d,inc)
  | .d => (.e,inc)
  | .e => (.f,inc)
  | .f => (.g,inc)
  | .g => (.inner,inc)
  | .back => if (x .aux).isSome then (.back,fun
    | .aux => .pop
    | .clauses => .push true
    | _ => .stay) else (.outer,fun _ => .stay)
  | .done => (.done,fun _ => .stay)

def program (seq : Bool) : Program Control Track Bool where
  start := .init
  answer
    | .done => some true
    | _ => none
  instruction q x := command seq x q
  input _ := none

abbrev S := State Control Track Bool
def unary (i : Nat) := List.replicate i true
def values (m n p : Nat) : Stacks Input Bool
  | .m => unary m
  | .n => unary n
  | .p => unary p

def entry (seq : Bool) (m n p : Nat) : S :=
  ⟨(program seq).start,fun i => match source seq i with
    | none => []
    | some j => values m n p j⟩

def ready (q : Control) (j a b r c : Nat) : S := ⟨q,fun
  | .width => unary (j+1)
  | .pred => unary j
  | .count => unary c
  | .one => unary 1
  | .two => unary 2
  | .clauses => unary a
  | .aux => unary b
  | .rounds => unary r⟩

def base (seq : Bool) (m p : Nat) := if seq then m+p else m
def size (seq : Bool) (n p : Nat) := if seq then (8*n+3)*p else 8*n+1

def finish (seq : Bool) (m n p : Nat) :=
  ready .done (base seq m p) n 0 0 (size seq n p)

end ATL.Complexity.ATSPrintSizes
