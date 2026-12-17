import ATL.Complexity.SATMaskLoop

/-! Compile each closure word to a fixed Boolean test with at most
four payload queries. A malformed word fails even if its prefix parses. -/
namespace ATL.Complexity.SATObligation
open Encoding SATIntervals TypeElimination

inductive Rule where
  | bad | free
  | neg (a b : Word)
  | disj (a b c : Word)
  | always (a b c : Word)
  | untilRule (a b c d : Word)
  deriving Repr

variable {k p : Nat}

def ofTree : InputFormula k p → Rule
  | f@(.neg a) => .neg (payload f) (payload a)
  | f@(.disj a b) => .disj (payload f) (payload a) (payload b)
  | f@(.always c a) => .always (payload f) (payload a) (payload (.next c f))
  | f@(.until c a b) => .untilRule (payload f) (payload a) (payload b) (payload (.next c f))
  | _ => .free

def compile (k p : Nat) (w : Word) : Rule :=
  match readTree k p w with
  | some (f,[]) => ofTree f
  | _ => .bad

def requests : Rule → List Word
  | .bad | .free => []
  | .neg a b => [a,b]
  | .disj a b c | .always a b c => [a,b,c]
  | .untilRule a b c d => [a,b,c,d]

def accept : Rule → Word → Bool
  | .free,[] => true
  | .neg ..,[f,a] => f != a
  | .disj ..,[f,a,b] => f == (a || b)
  | .always ..,[f,a,t] => f == (a && t)
  | .untilRule ..,[f,a,b,t] => f == (b || (a && t))
  | _,_ => false

def eval (r : Rule) (test : Word → Bool) := accept r ((requests r).map test)

theorem arity (r : Rule) : (requests r).length ≤ 4 := by cases r <;> simp [requests]

theorem decoded (f : InputFormula k p) : compile k p (payload f) = ofTree f := by
  rw [compile,payload,readTree_putTree]

theorem trailing (f : InputFormula k p) (b : Bool) (w : Word) :
    compile k p (putTree f (b :: w)) = .bad := by
  rw [compile,readTree_putTree]

theorem local_iff (f : InputFormula k p) (test : Word → Bool) :
    eval (compile k p (payload f)) test = true ↔ localRule (fun a => test (payload a) = true) f := by
  rw [decoded]
  cases f <;> simp [eval,ofTree,requests,accept,localRule]
  all_goals repeat' (generalize test _ = z; cases z <;> simp)

end ATL.Complexity.SATObligation
