import ATL.Complexity.ATSChallengerMenu
import ATL.Complexity.ATSFlagCounts

/-! No dimensions or clause oracle are supplied to this producer.
Only the standard word and power setup is used. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSClauses ATSVerifier.Family
open ATSFlagScan ATSFlagScan.Burst

def challengeWire : Track → Option (Unit ⊕ Unit)
  | .count => some (.inl ())
  | .index => some (.inr ())
  | _ => none

theorem menu_budget (n : Nat) : budget n ≤ 18*(n+1)^2 := by
  rw [budget,Nat.pow_two,Nat.succ_mul n (n+1),Nat.mul_succ n n,Nat.mul_add n (18*n) 7,
    Nat.mul_left_comm n 18]
  omega

def rootChallenge {n a : Nat} (M : Machine n a) (k d : Nat) (w : Word) :=
  menu (One.moves (CNF.translate (clauses M k d w)) none none)

theorem challenger_source {n a : Nat} (M : Machine n a) (k d : Nat) :
    Writes 0 k (exponent k d) (rootChallenge M k d) := by
  have b := letter 0 k (exponent k d) false
  apply binary (append (sizes M k d).1 b) b (machine (block true) true)
    challengeWire .out 18 2
  intro w
  let f := clauses M k d w
  let t := CNF.count f
  have eq : (machine (block true) true).enter challengeWire
      (Sum.elim (fun _ : Unit => guarded t []) (fun _ : Unit => [false])) =
      pos [] [] .menu t 0 0 0 [] := by
    unfold Program.enter pos
    congr 1
    funext i
    cases i <;> rfl
  change ∃ y, (machine (block true) true).Path
    ((machine (block true) true).enter challengeWire
      (Sum.elim (fun _ : Unit => guarded t []) (fun _ : Unit => [false])))
    (18*(max (guarded t []).length 1+1)^2) y ∧ _
  rw [eq]
  refine ⟨_,(menu_path [] [] (CNF.translate f) []).mono ?_,rfl,List.append_nil _⟩
  apply Nat.le_trans (menu_budget t)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [guarded,unary]

end ATL.Complexity.ATSRetained
