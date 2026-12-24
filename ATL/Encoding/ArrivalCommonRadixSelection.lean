import ATL.Encoding.ArrivalCommonRadixFactors

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
open Setup
variable {k b n M : Nat} {d : Menus k} (f : Fits d b n M) (a : Fin k)
include f

theorem price (j : Nat) (hj : j < (d a).val) :
    let z := Source.operands d a j b n
    (Source.frame z).length ≤ 65*M ∧ Select.steps z ≤ 150*M ∧ Repeat.price z ≤ 180*M := by
  obtain ⟨h,l⟩ := split f a
  have pos := f.positive
  have w := f.width
  have base := f.offset
  have g := header ((radices d).take a.val)
  have e := header ((radices d).drop (a.val+1))
  dsimp only [Repeat.price,Repeat.loadTime,Repeat.params,Repeat.config,Select.steps,
    Select.readTime,Select.raw,Select.drainCost,Select.drainTime,Select.chunk,
    Source.frame,Source.operands,Args.source]
  simp only [List.length_cons,List.length_append,putHeader_length,RadixRow.frame_length,
    List.length_reverse,chunk,Select.cost,List.length_nil]
  omega

theorem arityTime : Arity.time d a ≤ 12*M := by
  obtain ⟨h,l⟩ := split f a
  have := f.positive
  have := header ((radices d).take a.val)
  simp only [Arity.time,Arity.ticks,List.length_append,List.length_reverse,putHeader_length,
    List.length_nil]
  omega

theorem actionTime (t : Nat) (h : t ≤ (d a).val) :
    Repeat.time d a b n t ≤ t*(180*M) := by
  induction t with
  | zero => simp [Repeat.time]
  | succ t ih =>
    rw [Repeat.time,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (by omega)) (price f a t h).2.2

theorem toll :
    MenusRun.toll d b n a ≤ ((d a).val+1)*(220*M) := by
  have h := arityTime f a
  have c := actionTime f a _ (Nat.le_refl _)
  have := f.positive
  have := f.players
  obtain ⟨r,_⟩ := split f a
  rw [Nat.succ_mul,Nat.mul_left_comm _ 220]
  rw [Nat.mul_left_comm _ 180] at c
  simp only [MenusRun.toll,Inline.steps,Inline.middle,MenusRun.shift]
  split <;> split <;> omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
