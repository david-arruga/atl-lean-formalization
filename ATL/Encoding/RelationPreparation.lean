import ATL.Encoding.RelationLength

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (mask : Fin k.val → Bool)
open FiniteCGS

/-- Build each side once per state and retain every reply inspection
count alongside its destination. -/
def batch (s : Fin q) :=
  let G := (source X).target.game
  let left := ProfileCost.side G mask s
  let right := ProfileCost.side G (fun a => !(mask a)) s
  (left.1.map (fun h => right.1.map fun j =>
    let e := (X.rows s).evaluate fun a => if mask a then h a else j a
    (e.1.getD s,e.2)),left.2 + right.2)

def strip (ys : List (List (Fin q × Nat))) : Menu (Fin q) :=
  ys.map fun row => row.map Prod.fst

theorem batch_eq (s : Fin q) :
    strip (batch X mask s).1 = proposals (source X).target.game mask s := by
  simp only [strip,batch,List.map_map,Function.comp_def,ProfileCost.side,ProfileCost.erase,
    proposals,sideProfiles]
  rfl

theorem batch_cells :
    sum (fun s => (batch X mask s).2) ≤ 2*(k.val+1)*count X :=
  ProfileCost.sweep (source X).target.game mask

def bill (ys : List (List (Fin q × Nat))) :=
  (ys.map fun row => (row.map Prod.snd).sum).sum

theorem bill_bound (ys : List (List (Fin q × Nat))) (B : Nat)
    (h : ∀ row ∈ ys, ∀ e ∈ row, e.2 ≤ B) :
    bill ys ≤ RelationCheck.mass (strip ys)*B := by
  have one (row : List (Fin q × Nat)) (ok : ∀ e ∈ row, e.2 ≤ B) :
      (row.map Prod.snd).sum ≤ row.length*B := by
    induction row with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))) (ok _ (by simp))
  induction ys with
  | nil => simp [bill,strip,RelationCheck.mass]
  | cons row ys ih =>
    have a := one row (h row (by simp))
    have b := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [bill,strip,RelationCheck.mass,List.map_cons,List.sum_cons,List.length_map,Nat.add_mul]
    exact Nat.add_le_add a b

theorem batch_bound (s : Fin q) :
    bill (batch X mask s).1 ≤ entries (X.rows s).menus * (X.rows s).perProfile := by
  have e : RelationCheck.mass (strip (batch X mask s).1) = entries (X.rows s).menus := by
    rw [batch_eq]
    exact (proposal_mass (source X).target.game mask s).trans (GameBounds.product_eq _)
  rw [← e]
  apply bill_bound
  intro row hr x hx
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact (X.rows s).evaluate_bound _

end ATL.Encoding.Listed.Relation
