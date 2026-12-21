import ATL.Complexity.ClaimSize

/-! Sum over the product order of a numbering, including empty factors. -/
namespace ATL.Complexity.Numbering

private theorem chunks (m n : Nat) (f : Nat → Nat) :
    (List.ofFn fun i : Fin (m*n) => f i.val).sum =
      (List.ofFn fun i : Fin m =>
        (List.ofFn fun j : Fin n => f (n*i.val+j.val)).sum).sum := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.succ_mul,List.ofFn_add,List.sum_append]
    rw [List.ofFn_add (n := m) (m := 1),List.sum_append]
    simp only [Fin.val_castLE,Fin.val_natAdd,List.ofFn_succ,List.ofFn_zero,
      List.sum_cons,List.sum_nil,Nat.add_zero,Fin.val_zero,ih,Nat.mul_comm n m]

theorem weight_prod {α β : Type} {m n : Nat}
    (c : Numbering α m) (d : Numbering β n) (f : α × β → Nat) :
    (c.prod d).weight f = c.weight (fun x => d.weight (fun y => f (x,y))) := by
  let g (i : Nat) := if h : i < m*n then f ((c.prod d).decode ⟨i,h⟩) else 0
  have eq (i : Fin m) (j : Fin n) : g (n*i.val+j.val) = f (c.decode i,d.decode j) := by
    let x := (c.decode i,d.decode j)
    have val : ((c.prod d).encode x).val = n*i.val+j.val := by
      change n*(c.encode (c.decode i)).val + (d.encode (d.decode j)).val = _
      simp
    rw [← val]
    simp [g,x]
  have h := chunks m n g
  simp only [eq] at h
  exact (show (c.prod d).weight f = (List.ofFn fun i : Fin (m*n) => g i.val).sum by
    simp [weight,g]).trans h

end ATL.Complexity.Numbering
