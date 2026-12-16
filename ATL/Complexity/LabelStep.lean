import ATL.Complexity.LabelCode

namespace ATL.Complexity.LabelStep
open WordISA WordPath IndexMemory LabelCode
variable {flat : Bool} {q p a B : Nat} {s : RegionProgram.State} {b : Bank}
  {f : Fin q → Bool} (h : Ready flat q p a s b f B)
local notation "A" => cpu flat q p a s
include h

theorem point (i : Fin q) (v j : Nat) (r : Bank) :
    let z := s.row*q+i.val
    let x := (f i).toNat
    Path A B (test s b q i.val v j r) (width flat)
      (test s b q (i.val+1) x z (put r z x)) := by
  have space := h.space
  have l := i.isLt
  have lim : q ≤ B := by omega
  have idx : i.val ≤ B := by omega
  have one : 1 ≤ B := by omega
  have dst : s.row*q ≤ B := by omega
  have ad : s.row*q+i.val ≤ B := by omega
  have inc : i.val+1 ≤ B := by omega
  have bit := NextOperand.bit (f i) one
  dsimp only
  rw [← h.load i] at bit ⊢
  cases flat with
  | false =>
    refine .step rfl ⟨idx,lim⟩ ?_
    change Path (cpu false q p a s) B ⟨if i.val < q then .label else .install,_,_⟩ _ _
    rw [if_pos l]
    exact .step rfl ⟨idx,bit⟩ (.step rfl ⟨dst,idx,ad⟩
      (.step rfl ⟨ad,bit⟩ (.step rfl ⟨idx,one,inc⟩ (.refl _))))
  | true =>
    have cap := h.labels rfl
    have pb := Nat.le_trans (Nat.le_mul_of_pos_left p (show 0 < q by omega)) cap
    have al := h.live
    have e := LabelBank.range i (⟨a,al⟩ : Fin p)
    change i.val*p+a < q*p at e
    have x : i.val*p ≤ B := by omega
    have y : i.val*p+a ≤ B := by omega
    refine .step rfl ⟨idx,lim⟩ ?_
    change Path (cpu true q p a s) B ⟨if i.val < q then .label else .install,_,_⟩ _ _
    rw [if_pos l]
    exact .step rfl ⟨idx,pb,x⟩ (.step rfl ⟨x,show a ≤ B by omega,y⟩
      (.step rfl ⟨y,bit⟩ (.step rfl ⟨dst,idx,ad⟩
      (.step rfl ⟨ad,bit⟩ (.step rfl ⟨idx,one,inc⟩ (.refl _))))))

end ATL.Complexity.LabelStep
