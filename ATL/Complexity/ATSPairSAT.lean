import ATL.Complexity.ATSReplayJoin
import ATL.Complexity.ATSStackListing
import ATL.Complexity.ATSVerifierFamilyProjection

/-! A physical reader for the verifier pair convention. Count the
leading ones, consume the separator, then transfer exactly that many
bits to a temporary stack. Reversal restores the input order. The
remaining suffix is the entire witness, of any length. -/
namespace ATL.Complexity.ATSPairSAT
open Encoding ATSStack ATSVerifier.Family

def splitPair (u : Word) : Option (Word × Word) := do
  let (n,v) ← readHeader u
  if n ≤ v.length then some (v.take n,v.drop n) else none

theorem split_pair (w z : Word) : splitPair (pair w z) = some (w,z) := by
  simp [splitPair,pair,readHeader_putHeader]

theorem split_iff (u w z : Word) : splitPair u = some (w,z) ↔ u = pair w z := by
  refine ⟨?_,fun h => h.symm ▸ split_pair w z⟩
  simp only [splitPair,bind,Option.bind_eq_some_iff]
  rintro ⟨⟨n,v⟩,e,t⟩
  dsimp only at t
  split at t
  · cases t
    rw [(readHeader_iff ..).mp e,pair,List.take_append_drop,List.length_take]
    rw [Nat.min_eq_left (by assumption)]
  · contradiction

inductive Track where
  | source | count | tmp | word
  deriving DecidableEq

inductive Phase where
  | header | take | flip | done | bad
  deriving DecidableEq

instance : Listing Track where
  data := [.source,.count,.tmp,.word]
  mem k := by cases k <;> simp

instance : Listing Phase where
  data := [.header,.take,.flip,.done,.bad]
  mem p := by cases p <;> simp

def reader : Program Phase Track Bool where
  start := .header
  input k := match k with | .source => some id | _ => none
  answer p := match p with | .done => some true | .bad => some false | _ => none
  instruction p c :=
    let next (q : Phase) (e : Edits Track Bool := fun _ => .stay) := (q,e)
    match p with
    | .header =>
      match c .source with
      | none => next .bad
      | some true => next .header fun | .source => .pop | .count => .push true | _ => .stay
      | some false => next .take fun | .source => .pop | _ => .stay
    | .take =>
      match c .count,c .source with
      | none,_ => next .flip
      | some _,none => next .bad
      | some _,some b => next .take fun
        | .source | .count => .pop | .tmp => .push b | _ => .stay
    | .flip =>
      match c .tmp with
      | none => next .done
      | some b => next .flip fun | .tmp => .pop | .word => .push b | _ => .stay
    | .done | .bad => next p

abbrev Node := ATSStack.State Phase Track Bool

def state (p : Phase) (n : Nat) (u : Word) (v w : Word := []) : Node :=
  ⟨p,fun
    | .source => u
    | .count => List.replicate n true
    | .tmp => v
    | .word => w⟩

theorem same {x y : Node} (h : x.control = y.control)
    (e : ∀ i, x.stacks i = y.stacks i) : x = y := by
  cases x; cases y
  simp only [ATSStack.State.mk.injEq]
  exact ⟨h,funext e⟩

theorem start (u : Word) : reader.initial u = state .header 0 u := by
  apply same
  · rfl
  · intro i; cases i <;> try rfl
    exact List.map_id u

end ATL.Complexity.ATSPairSAT
