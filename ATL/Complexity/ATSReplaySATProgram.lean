import ATL.Complexity.ATSStackListing
import ATL.Complexity.ATSReplayPath
import ATL.Complexity.ATSReplaySAT

/-! MC-011. An eight-stack SAT subroutine. Two input tracks have the
same query. A validation pass removes the clause markers and signs
from the first copy and retains all name terminators. The second
pass tests each literal against that dictionary. Both the dictionary
and the certificate return to their initial orientations after each
test. Only top symbols are inspected by the instruction function. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack

inductive K where
  | source | outer | rev | book | cert | spent | key | used
  deriving DecidableEq

instance : Listing K where
  data := [.source,.outer,.rev,.book,.cert,.spent,.key,.used]
  mem k := by cases k <;> simp

inductive Slot where
  | a | b | c

instance : Listing Slot where
  data := [.a,.b,.c]
  mem k := by cases k <;> simp

/-- Literal number, satisfaction by earlier literals in the row, sign. -/
abbrev Label := Slot × Bool × Bool

inductive Q where
  | header
  | trailing
  | tag (i : Slot)
  | digit (i : Slot)
  | sign (i : Slot)
  | row
  | grab (i : Slot) (ok : Bool)
  | grabDigit (i : Slot) (ok : Bool)
  | grabSign (i : Slot) (ok : Bool)
  | reset (l : Label)
  | compareTag (l : Label) (same : Bool)
  | compareBit (l : Label) (same : Bool)
  | judge (l : Label) (same : Bool)
  | drain (i : Slot) (ok : Bool)
  | restoreCert (i : Slot) (ok : Bool)
  | restoreBook (i : Slot) (ok : Bool)
  | halt (b : Bool)

private def states (l : Label) (e : Bool) : List Q :=
  let i := l.1
  let ok := l.2.1
  [.header,.trailing,.tag i,.digit i,.sign i,.row,.grab i ok,.grabDigit i ok,
    .grabSign i ok,.reset l,.compareTag l e,.compareBit l e,.judge l e,
    .drain i ok,.restoreCert i ok,.restoreBook i ok,.halt e]

private theorem listed (l : Label) (e : Bool) (x : Q) (h : x ∈ states l e) :
    x ∈ (Listing.data (A := Label × Bool)).flatMap (fun p => states p.1 p.2) :=
  List.mem_flatMap.mpr ⟨(l,e),Listing.mem _,h⟩

instance : Listing Q where
  data := (Listing.data (A := Label × Bool)).flatMap (fun p => states p.1 p.2)
  mem q := by
    cases q with
    | header | trailing | row => apply listed (.a,false,false) false; simp [states]
    | tag i | digit i | sign i => apply listed (i,false,false) false; simp [states]
    | grab i b | grabDigit i b | grabSign i b | drain i b | restoreCert i b | restoreBook i b =>
      apply listed (i,b,false) false; simp [states]
    | reset l => apply listed l false; simp [states]
    | compareTag l e | compareBit l e | judge l e => apply listed l e; simp [states]
    | halt b => apply listed (.a,false,false) b; simp [states]

def init : K → Option Bool
  | .source | .outer => some false
  | .cert => some true
  | _ => none

def nextTag : Slot → Q
  | .a => .tag .b
  | .b => .tag .c
  | .c => .header

def nextLit (i : Slot) (ok : Bool) : Q :=
  match i with
  | .a => .grab .b ok
  | .b => .grab .c ok
  | .c => if ok then .row else .halt false

private def action (q : Q)
    (source : Op Bool := .stay) (outer : Op Bool := .stay)
    (rev : Op Bool := .stay) (book : Op Bool := .stay)
    (cert : Op Bool := .stay) (spent : Op Bool := .stay)
    (key : Op Bool := .stay) (used : Op Bool := .stay) : Q × Edits K Bool :=
  (q,fun
    | .source => source | .outer => outer | .rev => rev | .book => book
    | .cert => cert | .spent => spent | .key => key | .used => used)

private def bad := action (.halt false)

def instruction (q : Q) (t : Column K Bool) : Q × Edits K Bool :=
  match q with
  | .header =>
    match t .source with
    | none => bad
    | some b => action (if b then .tag .a else .trailing) (source := .pop)
  | .trailing =>
    if (t .source).isNone then action (.restoreBook .c true) else bad
  | .tag i =>
    match t .source with
    | none => bad
    | some b => action (if b then .digit i else .sign i) (source := .pop) (rev := .push b)
  | .digit i =>
    match t .source with
    | none => bad
    | some b => action (.tag i) (source := .pop) (rev := .push b)
  | .sign i =>
    if (t .source).isSome then action (nextTag i) (source := .pop) else bad
  | .row =>
    if (t .outer).getD false then action (.grab .a false) (outer := .pop)
    else action (.halt true)
  | .grab i ok =>
    action (if (t .outer).getD false then .grabDigit i ok else .grabSign i ok)
      (outer := .pop)
  | .grabDigit i ok =>
    action (.grab i ok) (outer := .pop) (used := .push ((t .outer).getD false))
  | .grabSign i ok =>
    action (.reset (i,ok,(t .outer).getD false)) (outer := .pop)
  | .reset l =>
    match t .used with
    | none => action (.compareTag l true)
    | some b => action (.reset l) (used := .pop) (key := .push b)
  | .compareTag l e =>
    match t .book with
    | none => bad
    | some b => action (if b then .compareBit l e else .judge l (e && (t .key).isNone))
      (book := .pop) (rev := .push b)
  | .compareBit l e =>
    let b := (t .book).getD false
    match t .key with
    | none => action (.compareTag l false) (book := .pop) (rev := .push b)
    | some k => action (.compareTag l (e && (b == k))) (book := .pop) (rev := .push b)
      (key := .pop) (used := .push k)
  | .judge l e =>
    if e then action (.drain l.1 (l.2.1 || ((t .cert).getD false == l.2.2)))
    else match t .cert with
      | none => action (.reset l)
      | some b => action (.reset l) (cert := .pop) (spent := .push b)
  | .drain i ok =>
    if (t .used).isNone then action (.restoreCert i ok)
    else action (.drain i ok) (used := .pop)
  | .restoreCert i ok =>
    match t .spent with
    | none => action (.restoreBook i ok)
    | some b => action (.restoreCert i ok) (spent := .pop) (cert := .push b)
  | .restoreBook i ok =>
    match t .rev with
    | none => action (nextLit i ok)
    | some b => action (.restoreBook i ok) (rev := .pop) (book := .push b)
  | .halt b => action (.halt b)

/-- Entry is from the distributed input stacks given by `init`. -/
def program : Program Q K Bool where
  start := .header
  answer := fun | .halt b => some b | _ => none
  instruction := instruction
  input := fun _ => none

abbrev S := State Q K Bool

def cfg (q : Q) (source outer rev book cert spent key used : Word) : S :=
  ⟨q,fun
    | .source => source | .outer => outer | .rev => rev | .book => book
    | .cert => cert | .spent => spent | .key => key | .used => used⟩

abbrev path := program.Path

theorem single {x y : S}
    (c : (program.tick x).control = y.control)
    (s : ∀ i, (program.tick x).stacks i = y.stacks i) : path x 1 y := by
  apply Program.Path.step
  generalize program.tick x = a at *
  cases a; cases y
  simp only [State.mk.injEq]
  exact ⟨c,funext s⟩

def Ends (x : S) (n : Nat) (b : Bool) :=
  ∃ y : S, path x n y ∧ y.control = .halt b

theorem before {x y : S} {n m t : Nat} {b : Bool}
    (p : path x n y) (e : Ends y m b) (h : n+m ≤ t) : Ends x t b := by
  obtain ⟨a,r,q⟩ := e
  exact ⟨a,(p.trans r).mono h,q⟩

theorem now {x : S} {n : Nat} {b : Bool} (h : (program.tick x).control = .halt b)
    (l : 1 ≤ n) : Ends x n b :=
  ⟨_,(Program.Path.step rfl).mono l,h⟩

end ATL.Complexity.ATSReplaySAT
