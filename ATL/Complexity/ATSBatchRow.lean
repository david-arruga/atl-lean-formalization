import ATL.Complexity.ATSServiceTrace

/-! Row-wise charges for predecessor requests. Only the player and
target terms have to be budgeted again at every state. The remaining
terms count the actual menus and memberships at the queried state.
No validity or oracle hypothesis is required. -/
namespace ATL.Complexity.ATSBatch
open Encoding ATSClauses ATSOracle ATSService

variable (x : Source)

def rate := 48*indexWidth (2*size x+1)+108

def fixed := 5*(x.players.val*x.states.val)+1

def units (s : Location x) :=
  Listed.choices (x.rows s).menus + 4*(x.rows s).weight + fixed x

def row (s : Location x) := units x s * rate x

theorem positive_grid :
    x.players.val ≤ x.players.val*x.states.val ∧
    x.states.val ≤ x.players.val*x.states.val := by
  constructor
  · exact Nat.le_mul_of_pos_right _ x.states.property
  · exact Nat.le_mul_of_pos_left _ x.players.property

theorem query_units (c : Team x) (t : Region x) (s : Location x) :
    CNF.count (form x c t s) ≤ units x s := by
  have g := positive_grid x
  have b := ATSQuery.bad_bound (q:=x.states.val) (fun i => t[i.val])
  have e := Nat.mul_le_mul_left x.players.val b
  rw [(CNF.counts _).2,form]
  obtain ⟨len,lit⟩ :=
    ATSQuery.size (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])
  rw [len,lit]
  unfold units fixed
  omega

theorem row_bound (c : Team x) (t : Region x) (s : Location x) :
    (request x c t s).cost ≤ row x s := by
  have g := positive_grid x
  have b := ATSQuery.bad_bound (q:=x.states.val) (fun i => t[i.val])
  have e := Nat.mul_le_mul_left x.players.val b
  have u := (limits x c t s).2.2.1
  have d := Nat.mul_le_mul (query_units x c t s)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 48 u) 40)
  have f : row x s = units x s * (48*indexWidth (2*size x+1)+40)+68*units x s := by
    rw [row,rate,Nat.mul_comm 68,← Nat.mul_add]
  rw [request_cost,f]
  dsimp only [overhead]
  rw [ATSQuery.write_cost,Nat.add_mul,Nat.mul_assoc]
  obtain ⟨len,lit⟩ :=
    ATSQuery.size (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])
  unfold form at d ⊢
  rw [len,lit]
  unfold units fixed at d ⊢
  omega

end ATL.Complexity.ATSBatch
