import ATL.Complexity.SATRegisterAll

/-! Move right by a tape-supplied offset. The left pin counts cells,
while the right pin holds the target and the origin stays fixed. -/
namespace ATL.Complexity.SATRegisterOffset
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterPins SATSlotLogic
open SATChildView DecisionLink DecisionSeq

def check := follow (write .secondEnd true .stay) (follow (SATSeek.seek .left)
  (BooleanLink.machine (fun y _ => !y) probe (SATClear.erase .secondEnd)))
def walk := DecisionCycle.loop (stop SATChildView.width true)
  (follow (liftPins check) (follow SATRegisterTape.advance SATRankReturn.hop))

variable (x : FormulaInput) (a b : Ink) (k i : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterTape.tape x a b

theorem different (r j : Nat) (hj : j ≤ B) (hr : r ≤ B) :
    ∃ t ≤ 4*B+17, Call (liftPins check) j (T (state (some k) i r)) t
      (!(decide (k = r))) j (T (state (some k) i r)) := by
  let p := state (some k) i r
  let q := parked (some k) i r j
  have u := SATTrial.put x p .secondEnd j rfl
  have v := SATSeek.find x q .left j r hj rfl
  have w := SATClear.remove x q .secondEnd r j hr rfl
  rw [show update q .secondEnd none = p by funext l; cases l <;> rfl] at w
  have hit : Call probe r (store q (SATIndex.result x)) 1 (decide (k = r)) r
      (store q (SATIndex.result x)) := by
    have z := InputCursor.unchanged (M := probe) (i := r) (s := store q (SATIndex.result x))
      (p := 0) (q := if k = r then 1 else 2) (m := .stay) rfl rfl
      (by simp [probe,flag,q,parked,state,origin,target,update])
    rw [Motion.offset,Int.add_zero] at z
    exact ⟨_,z,by by_cases h : k = r <;> simp [h,probe]⟩
  exact ⟨_,by omega,lift_call x a b (pass u (pass v (BooleanLink.call (fun y _ => !y) hit w)))⟩

theorem offset (n r j : Nat) (eq : r+n = k) (hk : k ≤ B) (cap : j+n ≤ B) :
    ∃ t ≤ (n+1)*(8*B+39), Call walk j (T (state (some k) i r)) t true (j+n : Nat)
      (T (state (some k) i k)) := by
  induction n generalizing r j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst r
    obtain ⟨_,ht,p⟩ := different x a b k i k j (by omega) hk
    rw [decide_eq_true rfl,Bool.not_true] at p
    exact ⟨_,by omega,DecisionCycle.done (stopped _ _ true)
      (fail (follow SATRegisterTape.advance SATRankReturn.hop) p)⟩
  | succ n ih =>
    obtain ⟨_,ht,p⟩ := different x a b k i r j (by omega) (by omega)
    rw [decide_eq_false (by omega : ¬ k = r),Bool.not_false] at p
    obtain ⟨_,hu,q⟩ := SATRegisterTape.next x a b (some k) i r j (by omega) (by omega)
    have step : Call SATRankReturn.hop j (T (state (some k) i (r+1))) 1 true (j+1 : Nat)
        (T (state (some k) i (r+1))) :=
      ⟨1,InputCursor.unchanged (m := .right) rfl rfl rfl,rfl⟩
    obtain ⟨_,hv,u⟩ := ih (r+1) (j+1) (by omega) (by omega)
    rw [Nat.succ_mul,show j+(n+1) = j+1+n by omega]
    exact ⟨_,by omega,DecisionCycle.again (stopped _ _ true) (pass p (pass q step)) u⟩

end ATL.Complexity.SATRegisterOffset
