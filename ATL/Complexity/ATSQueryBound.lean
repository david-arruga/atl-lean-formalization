import ATL.Complexity.ATSQueryWriter

/-! The length of the actual listed word pays for the chosen row,
the two masks' dimensions, the player directory and the complete
SAT query in named literals. No reduction of duplicate proposals
or validation of the singleton law is used in the accounting. -/
namespace ATL.Complexity.ATSQuery
open Encoding ATSClauses

variable (x : Listed.Source) (s : Fin x.states.val)
    (c : Fin x.players.val → Bool) (u : Fin x.states.val → Bool)

theorem row_budget :
    x.players.val + x.states.val + 3 + x.players.val*x.states.val +
      2*Listed.choices (x.rows s).menus + 2*(x.rows s).weight ≤
      (Listed.Wire.encode x).length := by
  rw [Listed.Wire.length,Nat.mul_add x.states.val,Nat.mul_comm x.states.val x.players.val]
  have z : 2*x.memberships ≤ x.memberships * (1+indexWidth x.states.val) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (indexWidth_pos _) _)
  have := x.local_choices s
  have := x.local_weight s
  unfold Listed.Source.framing
  omega

theorem bad_bound {q : Nat} (mask : Fin q → Bool) : (bad mask).length ≤ q :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem write_bound :
    (write (x.rows s) c u).cost ≤ 24 * (Listed.Wire.encode x).length := by
  rw [write_cost,Nat.add_mul,Nat.mul_assoc]
  have h := row_budget x s
  have t := bad_bound u
  have e := Nat.mul_le_mul_left x.players.val t
  omega

theorem dimensions :
    let N := (Listed.Wire.encode x).length
    let r := x.rows s
    let f := formula r c u
    variables r ≤ N ∧ f.length ≤ N ∧ CNF.occurrences f ≤ N ∧
    CNF.variables f ≤ 2*N+1 ∧ CNF.count f ≤ 2*N+1 := by
  have h := row_budget x s
  have t := bad_bound u
  have e := Nat.mul_le_mul_left x.players.val t
  dsimp only
  obtain ⟨len,lit⟩ := size (x.rows s) c u
  obtain ⟨v,d⟩ := CNF.counts (formula (x.rows s) c u)
  rw [v,d,len,lit]
  unfold variables
  omega

end ATL.Complexity.ATSQuery
