import ATL.Complexity.ATSReplayTrace
import ATL.Complexity.ATSReplayPath
import ATL.Complexity.ATSStackListing

/-! A finite-control stack program for the middle part of the verifier.
The left and right neighbours, unary budget, prior replies, unused certificate,
outgoing bits and final question occupy seven separate stacks. Even discarded
questions are cleared one bit at a time. -/
namespace ATL.Complexity.ATSOracleTape.Engine
open Encoding ATSStack
variable {n a : Nat}

inductive Track where
  | left | right | fuel | prior | cert | back | query

instance : Listing Track where
  data := [.left,.right,.fuel,.prior,.cert,.back,.query]
  mem i := by cases i <;> simp

inductive Control (n a : Nat) where
  | boot
  | run (q : Fin n) (s : Symbol a)
  | erase (q : Fin n) (s : Symbol a)
  | flip
  | done (b : Bool)
  | test

instance : Listing (Control n a) :=
  Listing.ofMap (fun x : (Option (Fin n × Symbol a) ⊕ Option (Fin n × Symbol a)) ⊕
      Option Bool => match x with
    | .inl (.inl none) => .boot
    | .inl (.inl (some (q,s))) => .run q s
    | .inl (.inr none) => .flip
    | .inl (.inr (some (q,s))) => .erase q s
    | .inr none => .test
    | .inr (some b) => .done b) (by
      rintro (_|⟨q,s⟩|⟨q,s⟩|_|b|_)
      · exact ⟨.inl (.inl none),rfl⟩
      · exact ⟨.inl (.inl (some (q,s))),rfl⟩
      · exact ⟨.inl (.inr (some (q,s))),rfl⟩
      · exact ⟨.inl (.inr none),rfl⟩
      · exact ⟨.inr (some b),rfl⟩
      · exact ⟨.inr none,rfl⟩)

def bit : Symbol a → Bool
  | .input b => b
  | _ => false

def answer : Control n a → Option Bool
  | .done b => some b
  | .test => some true
  | _ => none

def forward : Control n a → Bool
  | .test => true
  | _ => false

abbrev Action (n a : Nat) := Control n a × Edits Track (Symbol a)

def still (q : Control n a) : Action n a := (q,fun _ => .stay)

def move (i : Instruction n a) (o : Option Bool) (c : Column Track (Symbol a)) :
    Action n a :=
  (.run i.target (match i.move with
    | .left => (c .left).getD .blank
    | .stay => i.write
    | .right => (c .right).getD .blank), fun k =>
    match k with
    | .left => match i.move with
      | .left => .pop
      | .stay => .stay
      | .right => .push i.write
    | .right => match i.move with
      | .left => .push i.write
      | .stay => .stay
      | .right => .pop
    | .fuel => .pop
    | .back => match o with
      | none => .stay
      | some b => .push (.input b)
    | _ => .stay)

def command (T : Table n a) (u : Control n a) (c : Column Track (Symbol a)) :
    Action n a :=
  match u with
  | .boot => (.run T.start ((c .right).getD .blank),fun
    | .right => .pop
    | _ => .stay)
  | .run q s =>
    match T.answer q with
    | some b => still (.done b)
    | none =>
      match c .fuel with
      | none => still (.done false)
      | some _ =>
        match T.instruction q s with
        | .ordinary i o => move i o c
        | .ask l r =>
          match c .prior with
          | none => still .flip
          | some b => (.erase (if bit b then r else l) s,fun
            | .fuel | .prior => .pop
            | _ => .stay)
  | .erase q s =>
    match c .back with
    | none => still (.run q s)
    | some _ => (u,fun
      | .back => .pop
      | _ => .stay)
  | .flip =>
    match c .back with
    | none => still .test
    | some b => (.flip,fun
      | .back => .pop
      | .query => .push b
      | _ => .stay)
  | _ => still u

def program (T : Table n a) : Program (Control n a) Track (Symbol a) :=
  ⟨.boot,answer,command T,fun _ => none⟩

end ATL.Complexity.ATSOracleTape.Engine
