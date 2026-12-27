import ATL.Complexity.ATSOracleRoundsJoin
import ATL.Complexity.ATSStackListing

/-! A fixed controller for all numbers of rounds. Its six tracks come
in pairs. A forward and reverse transfer restores a pair. Reading the
past in reverse suffices for the presence mask. The return transfer
then emits the past in chronological order. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSStack
open ATSStack.Oracle (OpCode Table)

inductive Track where
  | word | tmp | old | past | left | aux
  deriving DecidableEq

inductive Stage where
  | header | undo | word | restore | seen | absent | known | pad
  deriving DecidableEq

inductive Phase where
  | visit (j : Stage)
  | ask
  | commit (b : Bool)
  | test (b : Bool)
  | finish (b : Bool)
  deriving DecidableEq

instance : Listing Track where
  data := [.word,.tmp,.old,.past,.left,.aux]
  mem i := by cases i <;> simp

instance : Listing Stage where
  data := [.header,.undo,.word,.restore,.seen,.absent,.known,.pad]
  mem i := by cases i <;> simp

instance : Listing Phase where
  data := Listing.data.map Phase.visit ++
    [.ask,.commit false,.commit true,.test false,.test true,.finish false,.finish true]
  mem i := by
    cases i with
    | visit j => simp [Listing.mem]
    | ask => simp
    | commit b | test b | finish b => cases b <;> simp

structure Visit where
  src : Track
  dst : Track
  emit : Bool → Option Bool
  last : Option Bool
  next : Phase

def task : Stage → Visit
  | .header => ⟨.word,.tmp,fun _ => some true,some false,.visit .undo⟩
  | .undo => ⟨.tmp,.word,fun _ => none,none,.visit .word⟩
  | .word => ⟨.word,.tmp,some,none,.visit .restore⟩
  | .restore => ⟨.tmp,.word,fun _ => none,none,.visit .seen⟩
  | .seen => ⟨.old,.past,fun _ => some true,none,.visit .absent⟩
  | .absent => ⟨.left,.aux,fun _ => some false,none,.visit .known⟩
  | .known => ⟨.past,.old,some,none,.visit .pad⟩
  | .pad => ⟨.aux,.left,fun _ => some false,none,.ask⟩

def shift (d : Visit) (b : Bool) : Edits Track Bool :=
  fun k => if k = d.src then .pop else if k = d.dst then .push b else .stay

def bank (w tmp old prev left aux : Word) : Stacks Track Bool
  | .word => w
  | .tmp => tmp
  | .old => old
  | .past => prev
  | .left => left
  | .aux => aux

def action : Phase → Column Track Bool → OpCode Phase Track Bool
  | .visit j,c =>
    let d := task j
    match c d.src with
    | none => .ordinary d.next (fun _ => .stay) d.last
    | some b => .ordinary (.visit j) (shift d b) (d.emit b)
  | .ask,_ => .ask (.commit false) (.commit true)
  | .commit b,_ =>
    .ordinary (.test b) (fun | .left => .pop | .old => .push b | _ => .stay) none
  | .test b,c =>
    .ordinary (if (c .left).isSome then .visit .header else .finish b) (fun _ => .stay) none
  | .finish b,_ => .ordinary (.finish b) (fun _ => .stay) none

def nextAnswer : Phase → Option Bool
  | .finish b => some b
  | _ => none

def controller : Table Phase Track Bool :=
  ⟨.visit .header,nextAnswer,action,fun _ => none⟩

abbrev Frame := Oracle.State Phase Track Bool
abbrev Path (O : Word → Bool) := Oracle.Path controller O

end ATL.Complexity.ATSOracleRounds
