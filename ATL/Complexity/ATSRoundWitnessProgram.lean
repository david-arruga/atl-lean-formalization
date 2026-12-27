import ATL.Complexity.ATSRoundWitness
import ATL.Complexity.ATSReplaySetupSingle

/-! A stack front end for a round verifier. Read the unary header
while building the two input tracks for the power generator. Check
the declared number of original input bits and compare the resulting
power to the certificate length. Both comparisons use unary pops.
The output on success is the entire request followed by the witness. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack ATSOracleTape

inductive Aux where
  | scanner | needed | original | len | tmp | result
  deriving DecidableEq

inductive Phase where
  | header | skip | compare | flip | restore | done | bad
  deriving DecidableEq

instance : Listing Aux where
  data := [.scanner,.needed,.original,.len,.tmp,.result]
  mem i := by cases i <;> simp

instance : Listing Phase where
  data := [.header,.skip,.compare,.flip,.restore,.done,.bad]
  mem i := by cases i <;> simp

abbrev Track := Raw.Track ⊕ Aux
abbrev Control (k : Nat) := Phase ⊕ Raw.Control (k-1)
abbrev Node (k : Nat) := ATSStack.State (Control k) Track Bool
abbrev Data := Stacks Raw.Track Bool
abbrev Extra := Stacks Aux Bool

def out : Track := .inr .result

def wire : Track → Option ATSPairSAT.Track
  | .inr .scanner | .inr .original => some .word
  | .inr .len | .inr .result => some .source
  | _ => none

def ops (b : Edits Aux Bool := fun _ => .stay)
    (a : Edits Raw.Track Bool := fun _ => .stay) : Edits Track Bool := Sum.elim a b

def command (k : Nat) (p : Phase) (c : Column Track Bool) : Control k × Edits Track Bool :=
  let go (q : Phase) (e : Edits Track Bool := ops) := (Sum.inl q,e)
  match p with
  | .header =>
    match c (.inr .scanner) with
    | none => go .bad
    | some true => go .header (ops
      (fun | .scanner => .pop | .needed => .push true | _ => .stay)
      (fun | .word | .base => .push true | _ => .stay))
    | some false => go .skip (ops fun | .scanner => .pop | _ => .stay)
  | .skip =>
    match c (.inr .needed),c (.inr .scanner) with
    | none,_ => (.inr (Setup.one k).start,ops)
    | some _,none => go .bad
    | some _,some _ => go .skip (ops fun | .needed | .scanner => .pop | _ => .stay)
  | .compare =>
    match c (.inl .right),c (.inr .len) with
    | none,none => go .flip
    | some _,some _ => go .compare (ops
      (fun | .len => .pop | _ => .stay)
      (fun | .right => .pop | _ => .stay))
    | _,_ => go .bad
  | .flip =>
    match c (.inr .original) with
    | none => go .restore
    | some b => go .flip (ops fun | .original => .pop | .tmp => .push b | _ => .stay)
  | .restore =>
    match c (.inr .tmp) with
    | none => go .done
    | some b => go .restore (ops fun | .tmp => .pop | .result => .push b | _ => .stay)
  | .done | .bad => go p

def front (k : Nat) : Program (Control k) Track Bool where
  start := .inl .header
  answer q := match q with
    | .inl .done => some true
    | .inl .bad => some false
    | _ => none
  instruction q c := match q with
    | .inl p => command k p c
    | .inr u =>
      match (Setup.one k).answer u with
      | some b => (.inl (if b then .compare else .bad),ops)
      | none =>
        let e := (Setup.one k).instruction u fun i => c (.inl i)
        (.inr e.1,ops (a:=e.2))
  input := fun _ => none

def extra (v : Word) (n : Nat) (u l z : Word) (tmp : Word := []) : Extra
  | .scanner => v
  | .needed => List.replicate n true
  | .original => u
  | .len => l
  | .result => z
  | .tmp => tmp

def phase (k : Nat) (p : Phase) (s : Data) (a : Extra) : Node k :=
  ⟨.inl p,Sum.elim s a⟩

def core (k : Nat) (x : Raw.Frame (k-1)) (a : Extra) : Node k :=
  ⟨.inr x.control,Sum.elim x.stacks a⟩

theorem same {k : Nat} {x y : Node k} (h : x.control = y.control)
    (r : ∀ i, x.stacks (.inl i) = y.stacks (.inl i))
    (t : ∀ i, x.stacks (.inr i) = y.stacks (.inr i)) : x = y := by
  have e : x.stacks = y.stacks := by
    funext j
    cases j with
    | inl i => exact r i
    | inr i => exact t i
  cases x; cases y
  simp only [ATSStack.State.mk.injEq]
  exact ⟨h,e⟩

end ATL.Complexity.ATSRoundWitness
