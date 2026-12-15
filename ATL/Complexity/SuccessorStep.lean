import ATL.Complexity.FenceExit

/-! No caller-supplied fences. The next tag may be at the first
blank after the input. All input, tag and output cells are restored. -/
namespace ATL.Complexity.SuccessorStep
open Encoding DecisionLink FieldCell RegionPass FieldPlan

abbrev machine := PaintLink.choose FenceExit.machine FenceLookup.machine

def time {q : Nat} (j : Nat) (i : Fin q) :=
  FenceLookup.cost q j + HitCall.cost j i + (j+q-i.val-1+(indexWidth q+1))

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (a : Layer)

theorem call (h : Window q j a) (pos : 0 < j) (cap : j ≤ w.length)
    (i : Fin q) (v : Word) (e : w.drop j = putIndex i v) :
    Call machine j (base w r a) (time j i) (atS r i) (edge j q) (base w r a) :=
  PaintLink.call _ (FenceLookup.call w r j a h pos cap i v e)
    (FenceExit.call w r j a _ h pos cap i)

theorem bound (i : Fin q) (N : Nat) (pos : 0 < j) (states : q ≤ N)
    (space : j+indexWidth q ≤ N) : time j i ≤ 10*(N+2)^2 := by
  have p := HitCall.bound j i N pos states space
  have g : 6*(N+2) ≤ 2*(N+2)^2 := by
    have := Nat.mul_le_mul_right (N+2) (show 3 ≤ N+2 by omega)
    rw [← Nat.pow_two] at this
    omega
  unfold time FenceLookup.cost
  omega

theorem encoded (x : GameInput) (s : Fin x.states.val) (v : Report x.states.val)
    (n : Nat) (lt : n < (GameQuery.hits x s v).length)
    (h : Window x.states.val (HitSchedule.offset x s n) a) :
    let w := encodeGame x
    ∃ t ≤ 10*(w.length+2)^2, Call machine (HitSchedule.offset x s n) (base w v a)
      t (GameQuery.hits x s v)[n] (HitSchedule.offset x s (n+1)) (base w v a) := by
  obtain ⟨p,e⟩ := RankAgreement.onto (x.rows s).menus n (by rw [GameQuery.length] at lt; exact lt)
  have cap := WordAddress.range x s p
  have pos : 0 < WordAddress.address x s p := by unfold WordAddress.address WordAddress.start; omega
  rw [← HitSchedule.addressEq,e] at cap pos
  obtain ⟨i,t,l,⟨u,g⟩,z⟩ := HitSchedule.each x s v n lt
  have states := (GameBounds.decoded (w := encodeGame x) (x := x) (by simp)).states
  let j := HitSchedule.offset x s n
  have first := FenceLookup.enter (encodeGame x) v j a h pos (by omega)
  have read := FieldLift.call (both (encodeGame x) v j a) z
  have y := PaintLink.call FenceExit.machine (DecisionSeq.pass first read)
    (FenceExit.call _ _ _ _ _ h pos (by omega) i)
  have m : (HitSchedule.offset x s (n+1) : Int) = edge j x.states.val := by
    unfold edge j HitSchedule.offset
    rw [Nat.succ_mul,Nat.add_assoc]
  rw [m]
  have cut := show j+indexWidth x.states.val ≤ (encodeGame x).length from cap
  have g1 := Nat.mul_le_mul_right ((encodeGame x).length+2)
    (show 3 ≤ (encodeGame x).length+2 by omega)
  rw [← Nat.pow_two] at g1
  exact ⟨_,by unfold FenceLookup.cost; omega,y⟩

end ATL.Complexity.SuccessorStep
