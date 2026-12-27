import ATL.Complexity.ATSFlagProduct

/-! Exact dimensions for all witness lengths, including the zero branch,
selector disjunction, link clauses, padded units and final tautology. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSClauses ATSPrintDimensions ATSVerifier.Family
variable {n a : Nat} (M : Machine n a) (k d : Nat)

theorem sizes :
    Counts 0 k (exponent k d) (fun w => CNF.count (clauses M k d w)) ∧
    Counts 0 k (exponent k d) (fun w => CNF.variables (clauses M k d w)) := by
  let j := exponent k d
  let H := fun w : Word => (w.length+2)^j
  let p := fun w : Word => (w.length+2)^k
  let c := constant 0 k j
  have t := horizonCount 0 k j
  have z := plus (witnessCount 0 k j) (c 1)
  have width := product (c 4) (plus t (c 1))
  have challenges := product t (product width (c (ClaimGame.tripleCount n a)))
  have final := product width (c (ClaimGame.cellCount n a))
  have base : Counts 0 k j (fun w => ATSVerifier.clauses n a (H w)) :=
    plus (plus (product (c 2) width) challenges) final
  have lits : Counts 0 k j (fun w => ATSVerifier.literals n a (H w)) :=
    plus (plus (product (c 4) width) (product (c 4) challenges)) (product (c 2) final)
  have len : Counts 0 k j (fun w => (clauses M k d w).length) := by
    have eq : (fun w => (clauses M k d w).length) =
        (fun w => (p w+1)*ATSVerifier.clauses n a (H w)+1) :=
      funext fun w => (Bounded.shape M (H w) (p w) w).1
    rw [eq]
    exact plus (product z base) (c 1)
  have occ : Counts 0 k j (fun w => CNF.occurrences (clauses M k d w)) := by
    have eq : (fun w => CNF.occurrences (clauses M k d w)) =
        (fun w => (p w+1)+(p w+1)*(ATSVerifier.clauses n a (H w) +
          ATSVerifier.literals n a (H w))) :=
      funext fun w => (Bounded.shape M (H w) (p w) w).2
    rw [eq]
    exact plus z (product z (plus base lits))
  have vol := plus len occ
  exact ⟨plus (plus vol len) (c 1),
    plus (plus (plus z (plus z (product (plus t (c 1)) final))) vol) (c 1)⟩

end ATL.Complexity.ATSRetained
