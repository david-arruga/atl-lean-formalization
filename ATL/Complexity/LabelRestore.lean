import ATL.Complexity.LabelBorrow

/-! Restore the saved field on underflow and cross it back to the
fence. The proof does not depend on the intermediate counter value. -/
namespace ATL.Complexity.LabelRestore
open Encoding AtomRegister LabelControl RegionTape DecisionLink TickPath

theorem clean (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length) :
    Path machine ⟨4,k+1,field s k os bs⟩ os.length
      ⟨4,k+os.length+1,field s k os os⟩ := by
  induction os generalizing s bs with
  | nil =>
    have e : bs = [] := by simpa using eq.symm
    subst bs; simp only [List.length_nil,Int.natCast_zero,Int.add_zero]
    exact .refl _
  | cons o os ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      let i := k+os.length+1
      have l : k+os.length < i := by unfold i; omega
      have h := ih (write s i (digit o b)) bs (by simpa using eq)
      rw [← AtomRegister.commute s k os bs i _ (.inr l),
        ← AtomRegister.commute s k os os i _ (.inr l)] at h
      have z := alter (field s k os os) i (digit o b) (digit o o) 4 4 .right
        (by decide) (by cases o <;> cases b <;> rfl)
      rw [List.length_cons,show k+((os.length+1 : Nat) : Int)+1 = i+Motion.right.offset by
        simp [i,Motion.offset]; omega]
      exact join h z

theorem reset (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length)
    (start : s k = fence) (stop : unpack (s (k+os.length+1)) = none) :
    Path machine ⟨3,k,field s k os bs⟩ (2*os.length+2) ⟨6,k,field s k os os⟩ := by
  have a := go (field s k os bs) k 3 4 .right (by decide) (by
    rw [AtomRegister.outside s k os bs k (by omega),start]; rfl)
  have b := clean s k os bs eq
  have c := go (field s k os os) (k+os.length+1) 4 6 .left (by decide) (by
    change (match unpack _ with
      | some (o,_) => (⟨4,.input o,.right⟩ : Instruction 8 21)
      | none => ⟨6,field s k os os (k+os.length+1),.left⟩) = _
    rw [AtomRegister.outside s k os os (k+os.length+1) (by omega),stop])
  rw [show k+os.length+1+Motion.left.offset = k+os.length by simp [Motion.offset]; omega] at c
  have d := CellSweep.left (M := machine) (p := 6) (s := field s k os os) k os.length rfl (by
    intro i l u
    obtain ⟨o,b,h⟩ := inside s k os os rfl i l u
    rw [h]; cases o <;> cases b <;> rfl)
  rw [show 2*os.length+2 = 1+os.length+1+os.length by omega]
  exact join (join (join a b) c) d

end ATL.Complexity.LabelRestore
