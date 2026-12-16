import ATL.Complexity.ActiveMenus

/-! Traverse only nontrivial digits. Each prefix reads its mask bit
once. A member extends the partial rank by Horner's rule. A nonmember
branches with an unchanged rank. The fold prepends to a shared suffix. -/
namespace ATL.Complexity.RankStream
open ActiveMenus

structure Result where
  rows : List Nat
  visits : Nat
  peak : Nat

def child (use : Bool) (n b : Nat) (i : Fin n) :=
  if use then b*n+i.val else b

def emit (mask : Nat → Bool) : List Entry → Nat → Result → Result
  | [], b, z => ⟨b :: z.rows,z.visits+1,max b z.peak⟩
  | x :: xs, b, z =>
    let use := mask x.player
    let r := (List.finRange x.radix).foldr
      (fun i acc => emit mask xs (child use x.radix b i) acc) z
    ⟨r.rows,r.visits+1,max b r.peak⟩

def visits : List Entry → Nat
  | [] => 1
  | x :: xs => x.radix * visits xs + 1

def ranks (mask : Nat → Bool) : List Entry → Nat → List Nat
  | [], b => [b]
  | x :: xs, b => (List.finRange x.radix).flatMap fun i =>
      ranks mask xs (child (mask x.player) x.radix b i)

theorem fold {α : Type} (f : α → Result → Result) (g : α → List Nat) (n : Nat)
    (h : ∀ i z, (f i z).rows = g i ++ z.rows ∧ (f i z).visits = n + z.visits)
    (l : List α) (z : Result) :
    (l.foldr f z).rows = l.flatMap g ++ z.rows ∧
    (l.foldr f z).visits = l.length*n + z.visits := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons,List.flatMap_cons,List.length_cons,Nat.succ_mul,
      (h _ _).1,(h _ _).2,ih.1,ih.2,List.append_assoc]
    exact ⟨trivial,by omega⟩

theorem measured (mask : Nat → Bool) (xs : List Entry) (b : Nat) (z : Result) :
    (emit mask xs b z).rows = ranks mask xs b ++ z.rows ∧
    (emit mask xs b z).visits = visits xs + z.visits := by
  induction xs generalizing b z with
  | nil => simp [emit,ranks,visits,Nat.add_comm]
  | cons x xs ih =>
    let v := child (mask x.player) x.radix b
    have h := fold (fun i => emit mask xs (v i)) (fun i => ranks mask xs (v i))
      (visits xs) (fun i => ih (v i)) (List.finRange x.radix) z
    unfold v at h
    simp only [emit,ranks,visits,h.1,h.2,List.length_finRange]
    exact ⟨trivial,by omega⟩

theorem linear (xs : List Entry) : visits xs + 1 ≤ 2*volume xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have e := Nat.mul_le_mul_left x.radix ih
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm x.radix 2] at e
    change x.radix * visits xs + 1 + 1 ≤ 2*(x.radix * volume xs)
    have := x.active
    omega

end ATL.Complexity.RankStream
