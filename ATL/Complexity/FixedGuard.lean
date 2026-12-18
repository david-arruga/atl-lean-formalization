import ATL.Complexity.InputCursor

/-! Read exactly k ones and a delimiter. Success returns to the
original input cell. A failed test needs no rewind. -/
namespace ATL.Complexity.FixedGuard
open Encoding TickPath DecisionLink DecisionSeq InputCursor
variable {a : Nat} {s : Tape a} {i : Int} {w : Word}

def expect (a : Nat) (b : Bool) : Machine 3 a where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ y := ⟨if y == .input b then 1 else 2,y,if b then .right else .stay⟩

def back (a : Nat) : Machine 2 a where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ y := ⟨1,y,.left⟩

def states : Nat → Nat
  | 0 => 3
  | k+1 => 3+((states k+(2+1))+1)

def scan (a : Nat) : (k : Nat) → Machine (states k) a
  | 0 => expect a false
  | k+1 => follow (expect a true) (follow (scan a k) (back a))

theorem test (b : Bool) (i : Int) (s : Tape a) :
    Call (expect a b) i s 1 (s i == .input b) (i+(if b then 1 else 0)) s := by
  let q : Fin 3 := if s i == .input b then 1 else 2
  have step : Path (expect a b) ⟨0,i,s⟩ 1
      ⟨q,i+(if b then Motion.right else Motion.stay).offset,s⟩ := unchanged rfl rfl rfl
  have ans : (expect a b).answer q = some (s i == .input b) := by
    unfold q
    cases (s i == .input b) <;> rfl
  cases b <;> exact ⟨q,step,ans⟩

theorem rewind (i : Int) (s : Tape a) : Call (back a) (i+1) s 1 true i s := by
  have step : Path (back a) ⟨0,i+1,s⟩ 1 ⟨1,i+1+Motion.left.offset,s⟩ :=
    unchanged rfl rfl rfl
  rw [show i+1+Motion.left.offset = i by change i+1+(-1) = i; omega] at step
  exact ⟨1,step,rfl⟩

theorem success (k : Nat) (h : At s i (putHeader k w)) :
    Call (scan a k) i s (2*k+1) true i s := by
  induction k generalizing i with
  | zero =>
    have e := test false i s
    rw [head h] at e
    simp at e
    exact e
  | succ k ih =>
    have e := test true i s
    rw [head h] at e
    have read : Call (expect a true) i s 1 true (i+1) s := e
    have result := pass read (pass (ih (tail h)) (rewind i s))
    rw [scan,show 2*(k+1)+1 = 1+(2*k+1+1) by omega]
    exact result

end ATL.Complexity.FixedGuard
