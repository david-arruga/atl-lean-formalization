import ATL.Complexity.SATRegisterTape

/-! Each successful predecessor step consumes one rank unit and
advances the unary cursor once. The last failing step ends at −3. -/
namespace ATL.Complexity.SATRegisterLoop
open Encoding SATCanvas SATRankOrder SATRegisterTape SATRegisterPins DecisionLink DecisionSeq
open DecisionCycle SATLocalRead SATQueryTape

def cycle := loop (stop SATChildView.width true) (follow previous SATRegisterTape.advance)
def price (b : Nat) := SATRankPrevious.budget b + 4*b+21
variable (x : FormulaInput) (a b : Ink) (k : Option Nat) (i : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterTape.tape x a b

theorem fits (j : Nat) : rank x j ≤ j := by
  rw [SATRankIndex.count]
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem run (n j r : Nat) (eq : rank x j = n) (hj : j ≤ B) (room : r+n ≤ B) :
    ∃ t ≤ (n+1)*price B, Call cycle j (T (state k i r)) t true (-3)
      (T (state k i (r+n))) := by
  induction n generalizing j r with
  | zero | succ n ih =>
    obtain ⟨_,le,l,y,p,post⟩ := SATRankPrevious.call x a j hj
    have q := SATChildQueries.parent (stack x b (state k i r)) p
    rw [Nat.succ_mul]
    cases y
    · obtain ⟨rfl,z⟩ := post
      first
      | omega
      | exact ⟨_,by unfold price; omega,DecisionCycle.done (stopped _ _ true)
          (fail SATRegisterTape.advance q)⟩
    · obtain ⟨u,rfl,lt,_,h⟩ := post
      first
      | omega
      | obtain ⟨_,ha,d⟩ := SATRegisterTape.next x a b k i r u (by omega) (by omega)
        obtain ⟨_,hb,f⟩ := ih u (r+1) (by omega) (by omega) (by omega)
        rw [show r+(n+1) = r+1+n by omega]
        exact ⟨_,by unfold price at hb ⊢; omega,again (stopped _ _ true) (pass q d) f⟩

theorem count (hi : i ≤ B) :
    ∃ t ≤ (B+1)*price B, Call cycle i (T (state k i 0)) t true (-3)
      (T (state k i (rank x i))) := by
  have cap := Nat.le_trans (fits x i) hi
  obtain ⟨_,le,p⟩ := run x a b k i (rank x i) i 0 rfl hi (by omega)
  rw [Nat.zero_add] at p
  exact ⟨_,Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap)),p⟩

end ATL.Complexity.SATRegisterLoop
