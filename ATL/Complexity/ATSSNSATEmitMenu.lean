import ATL.Complexity.ATSSNSATEmitScan

/-! Print every retained state name at the fixed width of the
directory. Each list at either level carries a unary length field.
Lengths are measured before serialization. Each copy of a bit on
the left side of an append is paid in the underlying tape model. -/
namespace ATL.Complexity.ATSSNSAT.Emit
open Encoding ATSClauses.Emit
variable {m n p : Nat}

/-- Form the state count by three word operations. Width calculation,
initialization and per-bit emission use the three-literal tariff. -/
def address (i : Place n p) : Tape :=
  ⟨putIndex (i.cast (states_length n p)) [],6*indexWidth ((8*n+3)*p)+6,by
    rw [putIndex_length,List.length_nil]
    omega⟩

theorem address_out (i : Place n p) :
    (address i).out = (Listed.Field.dest (states n p).length).bits i := by
  suffices ∀ {k q : Nat} (h : k = q) (j : Fin k), putIndex (j.cast h) [] = putIndex j [] from
    this (states_length n p) i
  rintro k _ rfl j
  rfl

variable (x : Instance m n p) (s : State n p) (a : Player m p) (v : Action n a)

/-- Three operations per retained cell for the length traversal,
plus setup. The search cost includes rejected destinations. -/
def proposal : Tape :=
  let r := selected x s a v
  let k := r.1.length
  extra (r.2+3*k+6) (join (unary k) (sweep address r.1))

theorem proposal_out :
    (proposal x s a v).out = (Listed.Field.dest (states n p).length).list.bits
      ((list x s a v).map (directory x).points.encode) := by
  simp only [proposal,extra,join,unary,selected_out,sweep_out,address_out]
  rfl

def proposalCost (q w : Nat) := q*(12*w+160)+32

theorem proposal_bound {q w : Nat} (hs : (8*n+3)*p ≤ q)
    (hw : indexWidth ((8*n+3)*p) ≤ w) :
    (proposal x s a v).cost ≤ proposalCost q w := by
  let r := selected x s a v
  have l : r.1.length ≤ q := Nat.le_trans (selected_bound x s a v).1 hs
  have cost : r.2 ≤ 128*q+12 := Nat.le_trans (selected_bound x s a v).2 (by omega)
  have sw := sweep_bound address r.1 (K := 6*w+6) (fun i _ => by
    change 6*indexWidth ((8*n+3)*p)+6 ≤ _
    omega)
  have sw' := Nat.le_trans sw (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2*(6*w+6)+8) l) 1)
  have h := join_bound (unary r.1.length) _ (Nat.le_refl _) sw'
  change r.2+3*r.1.length+6 + (join (unary r.1.length) (sweep address r.1)).cost ≤ _
  dsimp only [unary] at h ⊢
  rw [show 2*(6*w+6)+8 = 12*w+20 by omega,Nat.mul_add q] at h
  rw [proposalCost,Nat.mul_add q]
  omega

/-- The extra action tariff covers the two ranges and tagged
injections of the challenger, appending, length measurement and
the two-position menus of Boolean players. -/
def entry : Tape :=
  let l := actions n a
  extra (32*l.length+8) (join (unary l.length) (sweep (proposal x s a) l))

theorem entry_out :
    (entry x s a).out = (Listed.Field.dest (states n p).length).list.list.bits
      ((menu x s a).map fun ts => ts.map (directory x).points.encode) := by
  simp only [entry,extra,join,unary,sweep_out,proposal_out]
  change putHeader _ [] ++ _ =
    putHeader _ [] ++ List.flatMap (Listed.Field.dest (states n p).length).list.bits _
  rw [menu,List.length_map,List.length_map,List.flatMap_map,List.flatMap_map]

def menuCost (d q w : Nat) := d*(2*proposalCost q w+48)+24

theorem entry_bound {d q w : Nat} (dm : (actions n a).length ≤ d) (hs : (8*n+3)*p ≤ q)
    (hw : indexWidth ((8*n+3)*p) ≤ w) :
    (entry x s a).cost ≤ menuCost d q w := by
  have j := join_bound (unary (actions n a).length) _ (Nat.le_refl _)
    (sweep_bound (proposal x s a) (actions n a) (fun v _ => proposal_bound x s a v hs hw))
  have lim : (actions n a).length * (2*proposalCost q w+48) + 24 ≤ menuCost d q w :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ dm) _
  apply Nat.le_trans _ lim
  simp only [entry,extra,unary] at *
  rw [Nat.mul_add (actions n a).length] at j ⊢
  omega

end ATL.Complexity.ATSSNSAT.Emit
