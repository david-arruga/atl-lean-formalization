import ATL.Complexity.ATSClauseEmitScan

/-! MC-011. Each proposal and menu carries its own unary length
prefix. Count the traversal to find this length in addition to
writing the unary field. Retain all repeated proposals. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat} (x : Instance m n) (p : Point n) (a : Player m) (v : Action n a)

def visits : Nat := if p.2.isSome then 1 else 8*n+1

theorem visits_pos : 1 ≤ visits p := by
  unfold visits
  split <;> omega

theorem members_bound :
    (members x a v p).2 ≤ 64*visits p + 8 ∧
    (members x a v p).1.length ≤ visits p := by
  obtain ⟨i,t⟩ := p
  cases t with
  | none =>
    have hc := scan_bound x a v (points n)
    rw [points_length] at hc
    refine ⟨hc,?_⟩
    change (scan x a v (points n)).1.length ≤ 8*n+1
    rw [points_data,scan_out,List.length_map,← states_length]
    exact List.length_filter_le ..
  | some t => exact ⟨by change 3 ≤ 64*1+8; decide, Nat.le_refl _⟩

def proposal : Tape :=
  let r := members x a v p
  let k := r.1.length
  extra (r.2+k+2) (join (unary k) (sweep dest r.1))

theorem proposal_out (s : State n) :
    (proposal x (encode s,s) a v).out =
      (Listed.Field.dest (states n).length).list.bits ((list x s a v).map encode) := by
  simp only [proposal,extra,join,unary,members_out,sweep_out,dest_out]
  rfl

def cap : Nat := visits p * (12*indexWidth (8*n+1)+87)+19

theorem proposal_bound : (proposal x p a v).cost ≤ cap p := by
  obtain ⟨h,l⟩ := members_bound x p a v
  let r := members x a v p
  change r.2 ≤ 64*visits p + 8 at h
  change r.1.length ≤ visits p at l
  have sw := sweep_bound dest r.1 (K := 6*indexWidth (8*n+1)+4)
    (fun _ _ => Nat.le_refl _)
  have sw' := Nat.le_trans sw (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2*(6*indexWidth (8*n+1)+4)+8) l) 1)
  have b := join_bound (unary r.1.length) _ (Nat.le_refl _) sw'
  change r.2+r.1.length+2 + (join (unary r.1.length) (sweep dest r.1)).cost ≤ _
  dsimp only [unary] at b ⊢
  unfold cap
  have width : 2*(6*indexWidth (8*n+1)+4)+8 = 12*indexWidth (8*n+1)+16 := by omega
  rw [width] at b
  rw [Nat.mul_add (visits p)] at b ⊢
  omega

def entry : Tape :=
  let choices := actions n a
  extra (choices.length+2) (join (unary choices.length) (sweep (proposal x p a) choices))

theorem entry_out (s : State n) :
    (entry x (encode s,s) a).out =
      (Listed.Field.dest (states n).length).list.list.bits
        ((menu x s a).map fun ts => ts.map encode) := by
  simp only [entry,extra,join,unary,sweep_out,proposal_out]
  change putHeader _ [] ++ _ =
    putHeader _ [] ++ List.flatMap (Listed.Field.dest (states n).length).list.bits _
  rw [menu,List.length_map,List.length_map,List.flatMap_map,List.flatMap_map]

theorem entry_bound :
    (entry x p a).cost ≤ (actions n a).length * (2*cap p+15)+11 := by
  have b := join_bound (unary (actions n a).length) _ (Nat.le_refl _)
    (sweep_bound (proposal x p a) (actions n a) (fun v _ => proposal_bound x p a v))
  simp only [entry,extra,unary] at *
  rw [Nat.mul_add (actions n a).length] at b ⊢
  omega

end ATL.Complexity.ATSClauses.Emit
