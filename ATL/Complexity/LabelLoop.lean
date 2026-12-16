import ATL.Complexity.LabelStep

/-! Synchronise each completed iteration with one reference row
copy. The equality covers the entire dirty bit bank. -/
namespace ATL.Complexity.LabelLoop
open WordISA WordPath IndexMemory LabelCode
variable {flat : Bool} {q p a B : Nat} {s : RegionProgram.State} {b : Bank}
  {f : Fin q → Bool} (h : Ready flat q p a s b f B)
local notation "A" => cpu flat q p a s
include h

theorem lift {C n : Nat} {x y : RegionBank.Reg}
    (r : Path (RegionBank.copy s.row f) C x n y) (v j : Nat) :
    ∃ w z, Path A B (test s b q x.pos v j x.bits) (width flat*n)
      (test s b q y.pos w z y.bits) := by
  induction r generalizing v j with
  | refl => exact ⟨v,j,.refl _⟩
  | @step x y n live ok _ ih =>
    have l : x.pos < q := ok.1
    let i : Fin q := ⟨x.pos,l⟩
    obtain ⟨w,z,g⟩ := ih (f i).toNat (s.row*q+x.pos)
    simp only [RegionBank.copy,dif_pos l] at g
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨w,z,join (LabelStep.point h i v j x.bits) g⟩

theorem iterate (n : Nat) (l : n ≤ q) :
    let a := WordPath.iterate (RegionBank.copy s.row f).tick n ⟨0,s.mem.bits⟩
    a.pos = n ∧ ∃ w z, Path A B (test s b q 0 0 0 s.mem.bits) (width flat*n)
      (test s b q n w z a.bits) := by
  obtain ⟨p,_,_⟩ := RegionBank.path s.row f s.mem.bits (s.row+1) (Nat.lt_succ_self _)
  have aux {x y : RegionBank.Reg} {m C : Nat}
      (r : Path (RegionBank.copy s.row f) C x m y) (j : Nat) (le : j ≤ m) :
      let u := WordPath.iterate (RegionBank.copy s.row f).tick j x
      u.pos = x.pos+j ∧ Path (RegionBank.copy s.row f) C x j u := by
    induction r generalizing j with
    | refl =>
      have : j = 0 := by omega
      subst j; exact ⟨rfl,.refl _⟩
    | @step x y m live ok _ ih =>
      cases j with
      | zero => exact ⟨rfl,.refl _⟩
      | succ j =>
        obtain ⟨e,g⟩ := ih j (by omega)
        refine ⟨?_,.step live ok g⟩
        rw [WordPath.iterate,e]
        have lt : x.pos < q := ok.1
        simp [RegionBank.copy,lt,Nat.add_assoc,Nat.add_comm 1]
  obtain ⟨e,r⟩ := aux p n l
  simp only [Nat.zero_add] at e
  have g := lift h r 0 0
  rw [e] at g
  exact ⟨e,g⟩

end ATL.Complexity.LabelLoop
