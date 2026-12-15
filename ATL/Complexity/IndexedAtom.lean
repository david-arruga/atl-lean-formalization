import ATL.Complexity.IndexedRows

/-! Unconditional atom execution on the prepared tape. Every row,
including a singleton row, is sampled by the same finite control. -/
namespace ATL.Complexity.IndexedAtom
open Encoding RegionPass AtomSite RowLookup StackPush RegionTape DecisionLink LabelAddress
  FencedPrefix RowNavigation DecisionSeq RowOffsets Instructions

abbrev machine := follow (RowTrack.lift FirstAtom.beginRow)
  (follow (IndexedRows.traverse RowEnds.last RowPrevious.machine) (RowTrack.lift TagExit.machine))

variable (x : GameInput)
local notation "Stack" => List (Report x.states.val)

def layoutAt (st : Stack) := RowTrack.tape (marks x) (layout x st)

def Handles {n : Nat} (M : Machine n 45) (o : Op x.players.val x.atoms.val) (b : Nat) : Prop :=
  ∀ (i : Nat), i ∈ ProgramIndex.startsAt x → ∀ r, (encodeGame x).drop i = put o r →
    ∀ st out : Stack, st.length < x.formula.decode.nodeCount → RegionStack.step x o st = some out →
      ∃ t ≤ b, Call M i (layoutAt x st) t true i (layoutAt x out)

theorem lift {n : Nat} {M : Machine n 21} {o : Op x.players.val x.atoms.val} {b : Nat}
    (h : StackDriver.Handles M x o b) : Handles x (RowTrack.lift M) o b := by
  intro i m r e st out l p
  obtain ⟨t,le,g⟩ := h i m r e st out l p
  exact ⟨t,le,RowTrack.call _ g⟩

theorem atom (a : Fin x.atoms.val) :
    Handles x machine (.atom a) (AtomCriterion.cost (encodeGame x).length
      (RowLinks.cost (encodeGame x).length)) := by
  intro j mem r eq st out room step
  cases step
  have h : Here x j a := ⟨mem,r,eq⟩
  obtain ⟨t,l,p⟩ := FirstAtom.start x j a st h
  obtain ⟨u,k,c⟩ := IndexedRows.allRows x j a h (RowLinks.indexed x j a h) st room
  have exit := TagExit.resume x j a (cells (RegionEval.atom x a :: st)) h _
    (Nat.le_of_lt (before x j a (zero x) h))
  have g := pass (RowTrack.call (marks x) p) (pass c (RowTrack.call (marks x) exit))
  have f := footprint x st (Nat.le_of_lt room)
  have lim := (span x j a h).1
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have := Nat.mul_le_mul_right (sampleCost (encodeGame x).length+
    RowLinks.cost (encodeGame x).length+2) q
  exact ⟨_,by unfold AtomCriterion.cost; rw [Nat.succ_mul]; omega,g⟩

theorem mono {n : Nat} {M : Machine n 45} {o : Op x.players.val x.atoms.val} {b c : Nat}
    (h : Handles x M o b) (le : b ≤ c) : Handles x M o c := by
  intro i m r e st out l p
  obtain ⟨t,k,g⟩ := h i m r e st out l p
  exact ⟨t,Nat.le_trans k le,g⟩

theorem cubic (N : Nat) :
    AtomCriterion.cost N (RowLinks.cost N) ≤ 52*(N+2)^3 := by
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
  have b : sampleCost N+RowLinks.cost N+2 ≤ 36*k^2 := by
    change sampleCost N+20*k^2+2 ≤ _
    omega
  have p := Nat.mul_le_mul (show N+1 ≤ k by unfold k; omega) b
  rw [Nat.mul_left_comm k,Nat.mul_comm k,← Nat.pow_succ] at p
  have e : k^2 ≤ k^3 := Nat.pow_le_pow_right (by unfold k; omega) (by decide)
  change (N+1)*(sampleCost N+RowLinks.cost N+2)+_ ≤ 52*k^3
  rw [show 52 = 36+16 by decide,Nat.add_mul (36 : Nat)]
  exact Nat.add_le_add p (Nat.le_trans z (Nat.mul_le_mul_left 16 e))

end ATL.Complexity.IndexedAtom
