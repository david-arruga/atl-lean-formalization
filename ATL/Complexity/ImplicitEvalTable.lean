import ATL.Complexity.ImplicitValid

/-! The guard is first written in prefix order, with all leaves
resolved from the profile. Reversing this word puts the right child
before the left. The stack top at a binary operator is its left operand. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded ATSStack

variable {k : Nat}

def code (v : Fin k → Nat) : Guard k → Word
  | .top => [true,true]
  | .atom i t => [v i == t,true]
  | .neg f => [false,false] ++ code v f
  | .conj f g => [false,true,false] ++ (code v f ++ code v g)
  | .disj f g => [true,true,false] ++ (code v f ++ code v g)

inductive StateId | read | literal | op | combine (a : Bool) | done

instance : Listing StateId where
  data := [.read,.literal,.op,.combine false,.combine true,.done]
  mem i := by cases i with | combine a => cases a <;> simp | _ => simp

def table : ATSStack.Program StateId Bool Bool where
  start := .read
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q c :=
    let b := (c false).getD false
    let a := (c true).getD false
    match q with
    | .read =>
      if (c false).isSome then
        (if b then .literal else .op,fun | false => .pop | true => .stay)
      else (.done,fun _ => .stay)
    | .literal => (.read,fun | false => .pop | true => .push b)
    | .op =>
      if b then (.combine a,fun _ => .pop)
      else (.read,fun | false => .pop | true => .replace (!a))
    | .combine x =>
      (.read,fun | false => .pop | true => .replace (if b then x || a else x && a))
    | .done => (.done,fun _ => .stay)

def atState (q : StateId) (w r : Word) : State StateId Bool Bool :=
  ⟨q,fun | false => w | true => r⟩

theorem literal (w r : Word) (b : Bool) :
    table.Path (atState .read (true::b::w) r) 2 (atState .read w (b::r)) := by
  exact ⟨2,Nat.le_refl _,congrArg (State.mk _) (by funext i; cases i <;> rfl)⟩

theorem neg (w r : Word) (b : Bool) :
    table.Path (atState .read (false::false::w) (b::r)) 2 (atState .read w ((!b)::r)) := by
  exact ⟨2,Nat.le_refl _,congrArg (State.mk _) (by funext i; cases i <;> rfl)⟩

theorem binary (w r : Word) (a b d : Bool) :
    table.Path (atState .read (false::true::d::w) (a::b::r)) 3
      (atState .read w ((if d then a || b else a && b)::r)) := by
  exact ⟨3,Nat.le_refl _,congrArg (State.mk _) (by funext i; cases i <;> rfl)⟩

end ATL.Complexity.Implicit.Evaluate
