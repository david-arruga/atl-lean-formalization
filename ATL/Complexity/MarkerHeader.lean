import ATL.Complexity.MarkerTimed

/-! SAT-022. Check both fixed headers before the exponential decision procedure. The head returns to its starting cell on success. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open TickPath DecisionLink DecisionSeq InputCursor FixedGuard
variable {a : Nat} {s : Tape a} {i : Int} {w : Word}

def delimiter (a : Nat) : Machine 3 a where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ y := ⟨if y == .input false then 1 else 2,y,.right⟩

theorem read (i : Int) (s : Tape a) :
    Call (delimiter a) i s 1 (s i == .input false) (i+1) s := by
  let q : Fin 3 := if s i == .input false then 1 else 2
  have step : Path (delimiter a) ⟨0,i,s⟩ 1 ⟨q,i+Motion.right.offset,s⟩ := unchanged rfl rfl rfl
  have ans : (delimiter a).answer q = some (s i == .input false) := by
    unfold q
    cases (s i == .input false) <;> rfl
  exact ⟨q,step,ans⟩

def width : Nat → Nat
  | 0 => 3+((states 1+(2+1))+1)
  | k+1 => 3+((width k+(2+1))+1)

def check (a : Nat) : (k : Nat) → Machine (width k) a
  | 0 => follow (delimiter a) (follow (FixedGuard.scan a 1) (FixedGuard.back a))
  | k+1 => follow (expect a true) (follow (check a k) (FixedGuard.back a))

def matchesBoth (k : Nat) (w : Word) : Prop := ∃ v, w = putHeader k (putHeader 1 v)

theorem successBoth (k : Nat) (h : At s i (putHeader k (putHeader 1 w))) :
    Call (check a k) i s (2*(k+2)+1) true i s := by
  induction k generalizing i with
  | zero =>
    have e := read i s
    rw [head h] at e
    have u := pass e (pass (success 1 (tail h)) (rewind i s))
    exact u
  | succ k ih =>
    have e := FixedGuard.test true i s
    rw [head h] at e
    rw [check,show 2*(k+1+2)+1 = 1+(2*(k+2)+1+1) by omega]
    exact pass e (pass (ih (tail h)) (rewind i s))

end Single

end ATL.Complexity.Marker
