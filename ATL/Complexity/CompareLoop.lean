import ATL.Complexity.ComparePass

/-! Compare a complete marked index. Both outcomes restore the original
tape and return the head to the first bit of the field. -/
namespace ATL.Complexity.CompareLoop
open Encoding TapeView TapeSweep TickPath WidthControl WidthPass WidthReturn CompareControl ComparePass

def finish (l : Strip) (n : Nat) (w : Word) (ok : Bool) :=
  view (ctl ok 20) (zero :: bank l (plain n)) (suffixCells w)

theorem back_again (l : Strip) (d u w : Word) (ok : Bool) :
    Path compareTM (popped l d u w ok true) (u.length+1) (ready l d u w ok) := by
  have p := TapeSweep.reverse u.reverse tag tag (l := zero :: bank l d) (suffixCells w)
    (by simp) (live ok 16 (by decide)) (by intro b; rw [cmd]; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse] at p
  have e : compareTM.transition (ctl ok 16) zero = issue ok 2 zero .left := by rw [cmd]; rfl
  exact join p (back (l := bank l d) _ (by simp [bank]) (live ok 16 (by decide)) e)

theorem restored (l : Strip) (d w : Word) (ok : Bool) :
    Path compareTM (popped l d [] w ok false) (2*d.length+5) (finish l d.length w ok) := by
  have a := back (l := bank l d) (suffixCells w) (by simp [bank])
    (live ok 17 (by decide)) (x := zero) (y := zero) (q := ctl ok 18) (by rw [cmd]; rfl)
  have rev := TapeSweep.reverse (true :: d).reverse liveBit (fun _ => one)
    (l := zero :: l) (zero :: suffixCells w) (by simp) (live ok 18 (by decide))
    (by intro b; rw [cmd]; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.length_cons,← bank_eq,List.map_const',
    List.length_cons] at rev
  have e : (plain (d.length+1)).map liveBit = List.replicate (d.length+1) one := by
    simp [plain,liveBit,one]
  rw [← e] at rev
  have m := right l ((plain (d.length+1)).map liveBit ++ zero :: suffixCells w)
    (live ok 18 (by decide)) (x := zero) (y := zero) (q := ctl ok 19) (by rw [cmd]; rfl)
  have cross := forward (plain (d.length+1)) liveBit liveBit (zero :: l) (zero :: suffixCells w)
    (live ok 19 (by decide)) (by intro b; rw [cmd]; cases b <;> rfl)
  rw [show (plain (d.length+1)).length = d.length+1 by simp [plain]] at cross
  have p := join (join (join a rev) m) cross
  rw [show plain (d.length+1) = true :: plain d.length from List.replicate_succ,← bank_eq] at p
  rw [show 2*d.length+5 = 1+(d.length+1)+1+(d.length+1)+1 by omega]
  exact join p (right _ _ (live ok 19 (by decide)) (by rw [cmd]; rfl))

def cost (n : Nat) := 6*n+14

theorem loop (l : Strip) (d u w : Word) (ok : Bool) (n : Nat)
    (len : u.length = WidthLoop.rounds d) (cap : d.length+u.length ≤ n) :
    ∃ t ≤ u.length*cost n, ∃ result,
      Path compareTM (ready l d u w ok) t (finish l d.length (u ++ w) result) ∧
      (result = true ↔ IndexOrder.fits (mass d) ok u) := by
  induction u using IndexOrder.snoc_induction generalizing d w ok with
  | nil => simp [WidthLoop.rounds] at len
  | append_singleton u b ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at len cap ⊢
    let flag := IndexOrder.update ok (mass d%2 == 1) b
    have first := join (halve_pass l d (u ++ [b]) w ok)
      (pop_bit l (halve 0 d) u w ok _ _ b)
    rw [IndexOrder.smaller]
    by_cases h : 2 ≤ mass d
    · rw [decide_eq_true h] at first
      have ret := join first (back_again ..)
      rw [WidthLoop.more h] at len
      obtain ⟨t,le,res,path,e⟩ := ih (halve 0 d) (b :: w) flag (by omega)
        (by rw [size]; omega)
      have half : mass (halve 0 d) = mass d / 2 := by simpa using quotient 0 d
      rw [half] at e
      rw [size] at path
      rw [List.append_assoc,List.singleton_append,Nat.succ_mul]
      exact ⟨_,by unfold cost at *; omega,res,join ret path,e⟩
    · rw [decide_eq_false h] at first
      rw [WidthLoop.last h] at len
      have nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst u
      have path := join first (restored ..)
      rw [size] at path
      refine ⟨_,by simp [cost]; omega,flag,path,?_⟩
      change flag = true ↔ 0 + (!flag).toNat ≤ mass d / 2
      cases flag <;> simp <;> omega

end ATL.Complexity.CompareLoop
