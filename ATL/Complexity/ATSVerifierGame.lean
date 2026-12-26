import ATL.Complexity.ATSVerifierBound
import ATL.Complexity.ATSClauseCompose

/-! Compile a deterministic verifier with a free binary certificate
to a single listed predecessor question. H bounds the running time
and the entire paired input length. No accepting witness is needed
as input to the compiler. Costs are indexed operations. -/
namespace ATL.Complexity.ATSVerifier
open Encoding ATSClauses ATSOnWords
variable {n a : Nat} (M : Machine n a)

def HasWitness (H p : Nat) (w : Word) :=
  ∃ z : Word, z.length = p ∧ M.observe (putHeader w.length (w ++ z)) H = some true

def toGame (H p : Nat) (w : Word) : Emit.Tape :=
  let v := generate M H p w
  Emit.extra (v.cost+2) (CNF.toGame v.out)

theorem game (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    Represents (toGame M H p w).out (HasWitness M H p w) := by
  dsimp only [toGame,Emit.extra]
  rw [generate_out]
  exact (CNF.game_correct _).iff (correct M H p w h)

def gameBudget (b : Nat) := 49*b+21 + 65536*(2*b+1)^3

theorem game_cost (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    (toGame M H p w).cost ≤ gameBudget (factor n a * (H+1)^2) := by
  obtain ⟨_,_,_,v,c,t⟩ := all_bounds M H p w h
  have b := CNF.game_from_dimensions _ _ v c
  dsimp only [toGame,Emit.extra,gameBudget]
  rw [generate_out]
  omega

def gameFactor (n a : Nat) :=
  49*factor n a + 21 + 65536*(2*factor n a+1)^3

theorem game_six (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    (toGame M H p w).cost ≤ gameFactor n a * (H+1)^6 := by
  apply Nat.le_trans (game_cost M H p w h)
  let F := factor n a
  have u : 1 ≤ (H+1)^2 := Nat.one_le_pow _ _ (by omega)
  have v : (H+1)^2 ≤ (H+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : 2*(F*(H+1)^2)+1 ≤ (2*F+1)*(H+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  unfold gameFactor gameBudget
  rw [Nat.add_mul,Nat.add_mul (49*_)]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [Nat.mul_assoc 65536]
    apply Nat.mul_le_mul_left
    have r := Nat.pow_le_pow_left b 3
    rw [Nat.mul_pow,← Nat.pow_mul] at r
    exact r

theorem transfer (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    let t := toGame M H p w
    Promised t.out ∧ (Pre t.out ↔ HasWitness M H p w) ∧ (Holds t.out ↔ HasWitness M H p w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ gameFactor n a * (H+1)^6 :=
  ⟨(game M H p w h).1,(game M H p w h).pre,(game M H p w h).2,
    (toGame M H p w).paid,game_six M H p w h⟩

end ATL.Complexity.ATSVerifier
