import ATL.Complexity.ATSPrintDimensionsGame
import ATL.Complexity.ATSPrintIndexCost

/-! Charges for the physical final printer, including the full
width of the framed table it receives. The state count bounds
the length of each proposal. All charges are for the existing
programs and their fixed stack layouts. -/
namespace ATL.Complexity.ATSPrintDimensions
open ATSPrintIndex
variable {B K P N D S : Nat}

theorem times {x y c i : Nat} (h : x ≤ B) (g : y ≤ c*B^i) :
    x*y ≤ c*B^(i+1) := by
  apply Nat.le_trans (Nat.mul_le_mul h g)
  rw [Nat.pow_succ,Nat.mul_comm B,← Nat.mul_assoc]
  exact Nat.le_refl _

theorem menu (h : 1 ≤ B) (n : N ≤ B) (d : D ≤ B) :
    menuWidth N N D ≤ 7*B^3 ∧ menuTime N N D ≤ 52*B^3 := by
  have b : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have g : 1 ≤ B^3 := Nat.one_le_pow _ _ h
  have z : N*(2*N+1) ≤ 3*B^2 := times (i:=1) n (by rw [Nat.pow_one]; omega)
  have f : N*(19*N+6) ≤ 25*B^2 := times (i:=1) n (by rw [Nat.pow_one]; omega)
  unfold menuWidth menuTime proposalTime
  have x : D*(5*(N*(2*N+1))+(N*(19*N+6)+3)+6) ≤ 49*B^3 := times (i:=2) d (by omega)
  exact ⟨times (i:=2) d (by omega),by omega⟩

theorem row (h : 1 ≤ B) (k : K ≤ B) (p : P ≤ B) (n : N ≤ B) (d : D ≤ B) :
    rowWidth K P N N D ≤ 18*B^4 ∧ rowTime K P N N D ≤ 105*B^4 := by
  have a : 1 ≤ B^3 := Nat.one_le_pow _ _ h
  have b : B ≤ B^4 := Nat.le_self_pow (by decide) _
  obtain ⟨l,r⟩ := menu h n d
  have x : K*(2*menuWidth N N D+1) ≤ 15*B^4 := times (i:=3) k (by omega)
  have y : K*(5*menuWidth N N D+menuTime N N D+6) ≤ 93*B^4 :=
    times (i:=3) k (by omega)
  unfold rowWidth rowTime
  omega

theorem table (h : 1 ≤ B) (k : K ≤ B) (p : P ≤ B) (n : N ≤ B) (d : D ≤ B) :
    tableWidth K P N N D ≤ 38*B^5 ∧ tableTime K P N N D ≤ 209*B^5 := by
  have a : 1 ≤ B^4 := Nat.one_le_pow _ _ h
  have b : B ≤ B^5 := Nat.le_self_pow (by decide) _
  obtain ⟨l,r⟩ := row h k p n d
  have x : N*(2*rowWidth K P N N D+1) ≤ 37*B^5 := times (i:=4) n (by omega)
  have y : N*(5*rowWidth K P N N D+rowTime K P N N D+6) ≤ 201*B^5 :=
    times (i:=4) n (by omega)
  unfold tableWidth tableTime
  omega

theorem total (h : 1 ≤ B) (k : K ≤ B) (p : P ≤ B) (n : N ≤ B)
    (d : D ≤ B) (s : S ≤ B) :
    Final.cost K P N D S+tableWidth K P N N D ≤ 557*B^5 := by
  have b : B ≤ B^5 := Nat.le_self_pow (by decide) _
  have c : B^2 ≤ B^5 := Nat.pow_le_pow_right h (by decide)
  have m : (S+1)*(6*K+120) ≤ 252*B^2 := by
    have r := Nat.mul_le_mul (show S+1 ≤ 2*B by omega) (show 6*K+120 ≤ 126*B by omega)
    rw [Nat.mul_mul_mul_comm] at r
    rw [Nat.pow_two]
    exact r
  obtain ⟨l,r⟩ := table h k p n d
  unfold Final.cost
  omega

end ATL.Complexity.ATSPrintDimensions
