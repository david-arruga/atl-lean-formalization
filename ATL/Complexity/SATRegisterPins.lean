import ATL.Complexity.SATCommonDecision

/-! A unary target and counter share cells with two return addresses.
The four independent flags may coincide. -/
namespace ATL.Complexity.SATRegisterPins
open Encoding SATPins DecisionLink DecisionSeq

def target (k : Option Nat) := update empty .right k
def origin (k : Option Nat) (i : Nat) := update (target k) .firstEnd (some i)
def state (k : Option Nat) (i r : Nat) := update (origin k i) .left (some r)
def parked (k : Option Nat) (i r j : Nat) := update (state k i r) .secondEnd (some j)

def probe : Machine 3 alphabet where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if has .right z then 1 else 2,z,.stay⟩

def advance := follow (write .left false .right) (write .left true .stay)
def increment := follow (write .secondEnd true .stay)
  (follow (SATSeek.seek .left) (follow advance (SATClear.erase .secondEnd)))
def finish := follow (SATSeek.seek .left)
  (BooleanLink.machine (fun b _ => b) probe
    (follow (write .left false .stay) (SATClear.erase .firstEnd)))

variable (x : FormulaInput) (k : Option Nat) (i r : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "src" => SATIndex.result x

theorem read : Call probe r (store (state k i r) src) 1 (decide (k = some r)) r
    (store (state k i r) src) := by
  have v := InputCursor.unchanged (M := probe) (i := r) (s := store (state k i r) src)
    (p := 0) (q := if k = some r then 1 else 2) (m := .stay) rfl rfl
    (by simp [probe,flag,state,origin,target,update])
  rw [Motion.offset,Int.add_zero] at v
  exact ⟨_,v,by by_cases h : k = some r <;> simp [h,probe]⟩

theorem move (j : Nat) : Call advance r (store (parked k i r j) src) 2 true (r+1 : Nat)
    (store (parked k i (r+1) j) src) := by
  let p := update (parked k i r j) .left none
  have a := change (parked k i r j) src r .left false .right (.inr rfl)
  have b := SATTrial.put x p .left (r+1) rfl
  have e : update p .left (some (r+1)) = parked k i (r+1) j := by
    funext l; cases l <;> rfl
  rw [e] at b
  rw [Motion.offset,← Int.natCast_succ] at a
  exact pass a b

theorem step (j : Nat) (hj : j ≤ B) (hr : r < B) :
    Call increment j (store (state k i r) src) (1+(j+6+r+1+(2+(r+1+6+j+1+1))))
      true j (store (state k i (r+1)) src) := by
  have a := SATTrial.put x (state k i r) .secondEnd j rfl
  have b := SATSeek.find x (parked k i r j) .left j r hj rfl
  have c := SATClear.remove x (parked k i (r+1) j) .secondEnd (r+1) j hr rfl
  rw [show update (parked k i (r+1) j) .secondEnd none = state k i (r+1) by
    funext l; cases l <;> rfl] at c
  exact pass a (pass b (pass (move x k i r j) c))

theorem close (hr : r ≤ B) : Call finish 0 (store (state k i r) src)
    (0+6+r+1+(1+(1+(r+6+i+1+1)))) (decide (k = some r)) i (store (target k) src) := by
  have a := SATSeek.find x (state k i r) .left 0 r (Nat.zero_le _) rfl
  have b := change (state k i r) src r .left false .stay (.inr rfl)
  rw [Motion.offset,Int.add_zero,if_neg Bool.false_ne_true,show update (state k i r) .left none = origin k i by
    funext l; cases l <;> rfl] at b
  have c := SATClear.remove x (origin k i) .firstEnd r i hr rfl
  rw [show update (origin k i) .firstEnd none = target k by funext l; cases l <;> rfl] at c
  exact pass a (BooleanLink.call (fun y _ => y) (read x k i r) (pass b c))

end ATL.Complexity.SATRegisterPins
