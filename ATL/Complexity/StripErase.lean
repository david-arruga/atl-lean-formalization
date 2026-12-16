import ATL.Complexity.MaskCopy

/-! Find the first jointly vacant position and erase on the way back.
Neither the mask nor the hit stream has to be the longer one. -/
namespace ATL.Complexity.StripErase
open DecisionLink TickPath TransportMotion

variable {a : Nat}
structure Rule (a : Nat) where
  stop : Symbol a → Bool
  used : Symbol a → Bool
  clear : Symbol a → Symbol a

variable (f : Rule a)

def machine : Machine 4 a where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.right⟩
    else if p == 1 then
      if f.used x then ⟨1,x,.right⟩ else ⟨2,x,.left⟩
    else if f.stop x then ⟨3,x,.stay⟩ else ⟨2,f.clear x,.left⟩

variable (s : Tape a) (i : Int)
def stage (j : Int) : Tape a := fun k => if j < k then f.clear (s k) else s k

theorem down (n : Nat) (ne : ∀ j, i < j → j ≤ i+n → f.stop (s j) = false) :
    Path (machine f) ⟨2,i+n,stage f s (i+n)⟩ n ⟨2,i,stage f s i⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    let j := i+((n+1 : Nat) : Int)
    have h := ne j (by unfold j; omega) (by omega)
    have one : Path (machine f) ⟨2,j,stage f s j⟩ 1
        ⟨2,j+Motion.left.offset,stage f s (i+n)⟩ := by
      apply write rfl
      · simp [machine,stage,h,show i+n < j by unfold j; omega]
      · intro k g
        simp only [stage,show i+n < k ↔ j < k by unfold j at *; omega]
    rw [show j+Motion.left.offset = i+n by simp [Motion.offset,j]; omega] at one
    simpa only [Nat.add_comm 1 n] using join one (ih (fun k l u => ne k l (by omega)))

theorem call (n : Nat) (st : f.stop (s i) = true)
    (ne : ∀ j, i < j → j ≤ i+n → f.stop (s j) = false)
    (inside : ∀ j, i < j → j ≤ i+n → f.used (s j) = true)
    (edge : f.used (s (i+n+1)) = false)
    (far : ∀ j, i+n < j → f.clear (s j) = s j) :
    Call (machine f) i s (2*n+3) true i (stage f s i) := by
  have a : Path (machine f) ⟨0,i,s⟩ 1 ⟨1,i+1,s⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have b : Path (machine f) ⟨1,i+1,s⟩ n ⟨1,i+n+1,s⟩ := by
    rw [show i+n+1 = i+1+n by omega]
    apply TransportMotion.right _ _ rfl
    intro k l u
    simp [machine,inside k (by omega) (by omega)]
  have c : Path (machine f) ⟨1,i+n+1,s⟩ 1 ⟨2,i+n,s⟩ := by
    have p := InputCursor.unchanged (s := s) (M := machine f) (p := 1) (q := 2)
      (i := i+n+1) (m := .left) rfl rfl (by simp [machine,edge])
    rwa [show i+n+1+Motion.left.offset = i+n by simp [Motion.offset]; omega] at p
  have d := down f s i n ne
  have e : stage f s (i+n) = s := by
    funext j
    unfold stage
    split
    · exact far j (by assumption)
    · rfl
  rw [e] at d
  have z : Path (machine f) ⟨2,i,stage f s i⟩ 1 ⟨3,i+Motion.stay.offset,stage f s i⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [machine,stage,st]
  rw [show 2*n+3 = 1+n+1+n+1 by omega]
  refine ⟨3,?_,rfl⟩
  rw [show i+Motion.stay.offset = i by simp [Motion.offset]] at z
  exact join (join (join (join a b) c) d) z

end ATL.Complexity.StripErase
