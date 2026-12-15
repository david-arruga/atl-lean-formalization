import ATL.Complexity.LabelControl

/-! A borrow starts at the least significant digit. After the first
one, the control simply crosses the untouched high part. -/
namespace ATL.Complexity.LabelBorrow
open Encoding AtomRegister LabelControl RegionTape DecisionLink TickPath Decrement

def phase (b : Bool) : P := if b then 3 else 5

theorem tail (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length) :
    let v := field s k os bs
    Path machine ⟨5,k+os.length,v⟩ os.length ⟨5,k,v⟩ := by
  apply CellSweep.left _ _ rfl
  intro i l u
  obtain ⟨o,b,h⟩ := inside s k os bs eq i l u
  rw [h]; cases o <;> cases b <;> rfl

theorem change (s : Tape 21) (k : Int) (n : Nat) (o b : Bool) :
    Path machine ⟨3,k+n+1,write s (k+n+1) (digit o b)⟩ 1
      ⟨phase (!b),k+n,write s (k+n+1) (digit o (!b))⟩ := by
  have h := alter s (k+n+1) (digit o b) (digit o (!b)) 3 (phase (!b)) .left
    (by decide) (by cases o <;> cases b <;> rfl)
  rw [show k+n+1+Motion.left.offset = k+n by simp [Motion.offset]; omega] at h
  exact h

theorem debit (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length) :
    Path machine ⟨3,k+os.length,field s k os bs⟩ os.length
      ⟨phase (borrow bs),k,field s k os (predBits bs)⟩ := by
  induction os generalizing s bs with
  | nil =>
    have e : bs = [] := by simpa using eq.symm
    subst bs; simp only [List.length_nil,Int.natCast_zero,Int.add_zero]
    exact .refl _
  | cons o os ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      have len : os.length = bs.length := by simpa using eq
      let i := k+os.length+1
      let v := write s i (digit o (!b))
      have a := change (field s k os bs) k os.length o b
      rw [AtomRegister.commute s k os bs _ (digit o (!b)) (by omega)] at a
      rw [List.length_cons,show k+((os.length+1 : Nat) : Int) = i by unfold i; omega,
        Nat.add_comm os.length 1]
      cases b with
      | false =>
        have z := ih v bs len
        unfold v at z
        rw [← AtomRegister.commute s k os (predBits bs) i _ (by unfold i; omega)] at z
        exact join a z
      | true =>
        have z := tail v k os bs len
        dsimp only [v] at z
        have e : predBits (true :: bs) = false :: bs := by
          simp [predBits,invBits,BinaryCounter.digits,show (Bool.not ∘ Bool.not) = id by funext b; cases b <;> rfl]
        rw [e]
        have r := join a z
        rw [← AtomRegister.commute s k os bs _ (digit o (!true)) (by omega)] at r
        exact r

end ATL.Complexity.LabelBorrow
