import ATL.Complexity.ATSStackListing
import ATL.Complexity.ATSReplayPath
import ATL.Complexity.IndexOrder

/-! MC-011. A stack subroutine for the shared fixed-width address
field. The two unary inputs are the cardinality and the value. First
consume and check both, restoring them while copying the maximum
valid index and value to work stacks. Repeated halving outputs one
low bit at a time by pushing onto the supplied suffix. No transition
inspects a length or performs arithmetic on the counters. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack

inductive K where
  | size | input | limit | value | wide | small | output
  deriving DecidableEq

instance : Listing K where
  data := [.size,.input,.limit,.value,.wide,.small,.output]
  mem i := by cases i <;> simp

inductive Q where
  | start | read
  | copy (save : Bool)
  | halfLimit (odd : Bool)
  | halfValue (odd : Bool)
  | done (accepted : Bool)

instance : Listing Q where
  data := [.start,.read,.copy true,.copy false,.halfLimit true,.halfLimit false,
    .halfValue true,.halfValue false,.done true,.done false]
  mem i := by
    cases i with
    | start | read => simp
    | copy b | halfLimit b | halfValue b | done b => cases b <;> simp

private def action (q : Q)
    (size : Op Bool := .stay) (input : Op Bool := .stay)
    (limit : Op Bool := .stay) (value : Op Bool := .stay)
    (wide : Op Bool := .stay) (small : Op Bool := .stay)
    (output : Op Bool := .stay) : Q × Edits K Bool :=
  (q,fun
    | .size => size | .input => input | .limit => limit | .value => value
    | .wide => wide | .small => small | .output => output)

private def mark (b : Bool) : Op Bool := if b then .push true else .stay

def instruction (q : Q) (t : Column K Bool) : Q × Edits K Bool :=
  match q with
  | .start =>
    match t .size with
    | some true => action .read (size := .pop)
    | _ => action (.done false)
  | .read =>
    match t .size, t .input with
    | some true, some true =>
      action .read (size := .pop) (input := .pop) (wide := .push true) (small := .push true)
    | some true, none => action .read (size := .pop) (wide := .push true)
    | none, none => action (.copy true) (size := .push true)
    | _, _ => action (.done false)
  | .copy save =>
    match t .wide, t .small with
    | some _, some _ =>
      action (.copy save) (size := mark save) (input := mark save)
        (limit := .push true) (value := .push true) (wide := .pop) (small := .pop)
    | some _, none =>
      action (.copy save) (size := mark save) (limit := .push true) (wide := .pop)
    | none, _ => action (.halfLimit false)
  | .halfLimit odd =>
    if (t .limit).isSome then
      action (.halfLimit (!odd)) (limit := .pop) (wide := mark odd)
    else action (.halfValue false)
  | .halfValue odd =>
    if (t .value).isSome then
      action (.halfValue (!odd)) (value := .pop) (small := mark odd)
    else action (if (t .wide).isSome then .copy false else .done true) (output := .push odd)
  | .done b => action (.done b)

def program : Program Q K Bool where
  start := .start
  answer := fun | .done b => some b | _ => none
  instruction := instruction
  input := fun _ => none

abbrev S := State Q K Bool

def unary (n : Nat) : Word := List.replicate n true

def cfg (q : Q) (s i : Word) (x y u v : Nat) (tail : Word) : S :=
  ⟨q,fun
    | .size => s | .input => i | .limit => unary x | .value => unary y
    | .wide => unary u | .small => unary v | .output => tail⟩

def ready (q : Q) (n i : Nat) (tail : Word) : S :=
  cfg q (unary n) (unary i) 0 0 0 0 tail

/-- All controls preceding the endpoint are live. With a final
target, this witnesses the first halt and the exact stack contents. -/
def Route (x : S) (bound : Nat) (y : S) :=
  ∃ t ≤ bound, program.runFrom x t = y ∧
    ∀ s < t, program.answer (program.runFrom x s).control = none

variable {x y z : S} {a b : Nat}

theorem Route.path (h : Route x a y) : program.Path x a y := by
  obtain ⟨t,l,e,_⟩ := h
  exact ⟨_,l,e⟩

theorem Route.mono (h : Route x a y) (le : a ≤ b) : Route x b y := by
  obtain ⟨t,l,e⟩ := h
  exact ⟨_,Nat.le_trans l le,e⟩

theorem Route.trans (h : Route x a y) (g : Route y b z) : Route x (a+b) z := by
  obtain ⟨t,l,rfl,j⟩ := h
  obtain ⟨u,k,e,p⟩ := g
  refine ⟨_,Nat.add_le_add l k,by rw [Program.runFrom_add,e],?_⟩
  intro s lt
  by_cases v : s < t
  · exact j s v
  · rw [show s = t + (s-t) by omega,Program.runFrom_add]
    exact p _ (by omega)

theorem single (c : (program.tick x).control = y.control)
    (s : ∀ i, (program.tick x).stacks i = y.stacks i)
    (live : program.answer x.control = none := by rfl) : Route x 1 y := by
  refine ⟨1,Nat.le_refl _,?_,?_⟩
  · change program.tick x = _
    generalize program.tick x = w at *
    cases w; cases y
    simp only [State.mk.injEq]
    exact ⟨c,funext s⟩
  · intro j h
    obtain rfl : j = 0 := by omega
    exact live

end ATL.Complexity.ATSPrintIndex
