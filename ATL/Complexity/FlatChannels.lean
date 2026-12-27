import ATL.Completeness.MoveTable
import ATL.Complexity.FlatForward

/-! A cubic block suffices for one challenge and one unary vote per declared player, including unused names. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}

open Listed.Certificate

theorem transmit (v : Fin k → Nat) {N D : Nat} (l : D*k ≤ N) (h : ∀ i, v i < D) :
    ∃ y : Word, y.length = N ∧ ∀ i : Fin k, ATSPromise.Guess.value y i.val = v i := by
  have j : (Listed.Certificate.bits (pack v)).length ≤ N := by
    rw [bits_length]
    exact Nat.le_trans (Guarded.sum_constant _ D h) l
  let r := List.replicate (N-(Listed.Certificate.bits (pack v)).length) false
  refine ⟨Listed.Certificate.bits (pack v) ++ r,by simp [r]; omega,fun i => ?_⟩
  have a := ATSCell.extendBits (pack v) ⟨i.val,by simp [pack]⟩ r
  simpa [pack] using a

abbrev Profile (n : Nat) (w : Word) := Fin n → Fin (base w+base w)

def speaks (σ : Fin k → Fin n) (f : Tree k p) (j : Profile n (tree f)) (y : Word) :=
  ATSPromise.Guess.value y 0 = MoveTable.vote (base (tree f)) (base (tree f)) j % base (tree f) ∧
  (∀ i, f.decode.support i → ballot y i = (j (σ i)).val) ∧
  (∀ i, ¬ f.decode.support i → ballot y i = base (tree f))

theorem send (σ : Fin k → Fin n) (f : Tree k p) (j : Profile n (tree f))
    {N : Nat} (l : k+1 ≤ N) (g : base (tree f)+base (tree f) ≤ N*N) :
    ∃ y : Word, y.length = N^3 ∧ speaks σ f j y := by
  classical
  let b := base (tree f)
  let v : Fin (k+1) → Nat := Fin.cases (MoveTable.vote b b j % b)
    (fun i => if f.decode.support i then (j (σ i)).val else b)
  have h : 0 < b := Nat.succ_pos _
  have fit (i) : v i < b+b := by
    cases i using Fin.cases with
    | zero => exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h) (Nat.le_add_right ..)
    | succ i =>
      simp only [v,Fin.cases_succ]
      split
      · exact (j _).isLt
      · omega
  have t : (b+b)*(k+1) ≤ N^3 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul g l
  obtain ⟨y,d,e⟩ := transmit v t fit
  refine ⟨y,d,e 0,fun i a => ?_,fun i a => ?_⟩ <;>
    simpa [v,a,ballot] using e i.succ

end ATL.Complexity.FlatSAT
