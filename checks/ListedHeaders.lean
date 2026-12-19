import ATL.Encoding.ListedCachedBudget

/-! Terminated and unterminated unary signatures, including carry chains. -/
namespace ATL.Checks.ListedHeaders
open Encoding Encoding.Listed.Wire.Pull
open Header

def summary (n : Nat) :=
  let s := scan (putHeader n [true,false])
  (s.counter.visits,(pad s.prev).length,s.extra)

theorem boundaries :
    summary 0 = (0,1,0) ∧ summary 1 = (1,1,3) ∧
    summary 7 = (11,3,21) ∧ summary 8 = (15,3,26) ∧
    summary 9 = (16,4,29) := by decide +kernel

def third (r : Word) :=
  let t := Header.execute (putHeader 2 (putHeader 1 r))
  (t.1.report.result,t.1.report.bits,t.2)

theorem failures :
    third [] = (.malformed,5,9) ∧
    third [false,true] = (.malformed,6,9) ∧
    third (List.replicate 7 true) = (.malformed,12,27) ∧
    third (putHeader 8 []) = (.malformed,14,35) := by decide +kernel

def test (n : Nat) : Bool :=
  let suffix : Word := [true,false,true]
  let a := scan (putHeader n suffix)
  let b := scan (List.replicate n true)
  a.rest == some suffix && a.bits == n+1 &&
  a.out.isSome == decide (0 < n) &&
  Arithmetic.number a.counter.digits == n &&
  a.counter.visits + ones a.counter.digits == 2*n &&
  (pad a.prev).length == indexWidth n && pad a.prev == Arithmetic.limit n &&
  b.out.isNone && b.bits == n && b.counter == a.counter &&
  b.extra + ones b.counter.digits == 3*n

/-- info: true -/
#guard_msgs in
#eval (List.range 1026).all test

end ATL.Checks.ListedHeaders
