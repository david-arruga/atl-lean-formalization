import ATL.Complexity.SampleLoop

/-! A sufficient condition for the full atom handler. The two
navigation machines are parameters, not yet implementations. -/
namespace ATL.Complexity.AtomCriterion
open Encoding RegionPass AtomSite RowLookup StackPush RegionTape DecisionLink LabelAddress
  FencedPrefix RowNavigation DecisionSeq StackDriver BooleanCore

variable {m n : Nat} {M : Machine m 21} {P : Machine n 21}
  (x : GameInput) (a : Fin x.atoms.val) {b : Nat}

abbrev machine (M : Machine m 21) (P : Machine n 21) :=
  follow FirstAtom.beginRow (follow (SampleLoop.traverse M P) TagExit.machine)

def cost (N b : Nat) :=
  (N+1)*(sampleCost N+b+2)+(2*N+18+2*(N*(N+1))+8*(N+2)^2)

theorem handles (nav : ∀ j, Here x j a → Links M P x j a b) :
    Handles (machine M P) x (.atom a) (cost (encodeGame x).length b) := by
  intro j mem r eq st out room step
  cases step
  have h : Here x j a := ⟨mem,r,eq⟩
  obtain ⟨t,l,p⟩ := FirstAtom.start x j a st h
  obtain ⟨u,k,c⟩ := SampleLoop.allRows x j a h (nav j h) st room
  have exit := TagExit.resume x j a (cells (RegionEval.atom x a :: st)) h _ (Nat.le_of_lt (before x j a (zero x) h))
  have g := pass p (pass c exit)
  have f := footprint x st (Nat.le_of_lt room)
  have lim := (span x j a h).1
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have := Nat.mul_le_mul_right (sampleCost (encodeGame x).length+b+2) q
  exact ⟨_,by unfold cost; rw [Nat.succ_mul]; omega,g⟩

theorem poly (N c d : Nat) :
    cost N (c*(N+2)^d) ≤ (c+32)*(N+2)^(d+3) := by
  let k := N+2
  have a : sampleCost N+2 ≤ 16*k^2 := by
    unfold sampleCost k
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.mul_left_comm N 4,Nat.mul_comm N 2,Nat.mul_comm N 7]
    omega
  have z : 2*N+18+2*(N*(N+1))+8*(N+2)^2 ≤ 16*k^2 := by
    unfold k
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm N 2]
    omega
  have rise (i j : Nat) (le : i ≤ j) : k^i ≤ k^j :=
    Nat.pow_le_pow_right (by unfold k; omega) le
  have inner : sampleCost N+c*k^d+2 ≤ (c+16)*k^(d+2) := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left c (rise d (d+2) (by omega))
    have := Nat.mul_le_mul_left 16 (rise 2 (d+2) (by omega))
    omega
  have outer := Nat.mul_le_mul (show N+1 ≤ k by unfold k; omega) inner
  rw [Nat.mul_left_comm k,Nat.mul_comm k,← Nat.pow_succ] at outer
  have tail := Nat.mul_le_mul_left 16 (rise 2 (d+3) (by omega))
  change (N+1)*(sampleCost N+c*k^d+2)+_ ≤ (c+32)*k^(d+3)
  rw [show c+32 = c+16+16 by omega,Nat.add_mul (c+16)]
  exact Nat.add_le_add outer (Nat.le_trans z tail)

theorem polynomial (c d : Nat)
    (nav : ∀ j, Here x j a → Links M P x j a (c*((encodeGame x).length+2)^d)) :
    Handles (machine M P) x (.atom a) ((c+32)*((encodeGame x).length+2)^(d+3)) :=
  mono (handles x a nav) (poly ..)

end ATL.Complexity.AtomCriterion
