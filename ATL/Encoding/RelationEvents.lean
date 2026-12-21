import ATL.Encoding.RelationSetup

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


/-- Execute both setup passes and the full matrix even for a
well-framed instance whose intersections later invalidate the answer. -/
def run (z : Instance) (back : Bool) : Option Bool × Nat :=
  let X := setup (lhs z) (selected z)
  let Y := setup (rhs z) (selected z)
  let n := z.left.states.val*z.states.val
  let D := compute X.data Y.data back n
  let out := if X.ok && Y.ok then some (get D z.left.start z.point) else none
  (out,X.events+Y.events+total D)

theorem run_eq (z : Instance) (back : Bool) :
    (run z back).1 = test (pair.bits z) back := by
  rw [encoded]
  simp only [run,ok_eq,data_eq,solve,answer]
  rfl

theorem run_price (z : Instance) (back : Bool) :
    (run z back).2 ≤ 2*allowance z.left.players.val (pair.bits z).length +
      2*(pair.bits z).length^(2*z.left.players.val+4) := by
  simp only [run,data_eq,Nat.two_mul (allowance ..)]
  exact Nat.add_le_add (Nat.add_le_add (setup_le _ _ (both z).1)
    (setup_le _ _ (both z).2)) (probe_bound z back)

/-- The counters cover field attempts, generated profile cells, proposal
inspections and reply lookups. A retained matrix cell, a label test and
a primitive machine instruction are different units. -/
def meter (w : Word) (back : Bool) : Option Bool × Nat :=
  let read := pair.run w
  match read.1 with
  | some (z,[]) =>
    let ans := run z back
    (ans.1,read.2+ans.2)
  | _ => (none,read.2)

theorem erase_meter (w : Word) (back : Bool) :
    (meter w back).1 = test w back := by
  unfold meter
  dsimp only
  split
  · rename_i z h
    rw [run_eq,show w = pair.bits z from (decoded w z).mp (by simp [decode,h])]
  · unfold test decode
    split
    · solve_by_elim
    · rfl

def budget (k B : Nat) := B+1+(2*allowance k B + 2*B^(2*k+4))

theorem fixed_word (w : Word) (back : Bool) (K : Nat)
    (h : ∀ z, decode w = some z → z.left.players.val ≤ K) :
    (meter w back).2 ≤ budget K w.length := by
  unfold meter
  dsimp only
  split
  · rename_i z e
    have d : decode w = some z := by simp [decode,e]
    have a := h z d
    have b := z.left.players.property
    have c := (both z).1.players
    rw [budget]
    apply Nat.add_le_add (attempts w)
    rw [(decoded _ _).mp d]
    apply Nat.le_trans (run_price z back)
    have pos : 0 < (pair.bits z).length := Nat.lt_of_lt_of_le b c
    have t := Nat.pow_le_pow_right pos a
    have r := Nat.mul_le_mul_right (per (pair.bits z).length) t
    have u := Nat.mul_le_mul_left (pair.bits z).length r
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t)) u)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t))) u))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega)))
  · exact Nat.le_trans (attempts w) (Nat.le_add_right ..)

end ATL.Encoding.Listed.Relation
