import ATL.Encoding.ListedRequestWidths

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

open Arithmetic Header

theorem pred_potential (u : Word) (pos : 0 < number u) :
    (predDigits u).2.2 + ones u = ones (predDigits u).1 + 2 := by
  induction u with
  | nil => simp [nil_number] at pos
  | cons b u ih =>
    cases b
    · simp [cons_number] at pos
      have h := ih pos
      simp only [predDigits,ones,Bool.toNat_true,Bool.toNat_false]
      omega
    · simp [predDigits,ones]
      omega

theorem zero_weight (u : Word) (h : number u = 0) : ones u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [cons_number] at h
    cases b <;> simp [ones] at h ⊢
    exact ih (by omega)

/-- Descending register states after each borrow. Keeping the states
is for the proof of the generated action order. -/
def drain : Nat → Word → List Word × Nat
  | 0, _ => ([],0)
  | n+1, u =>
    let step := predDigits u
    let tail := drain n step.1
    (step.1 :: tail.1,step.2.2+tail.2)

theorem drain_eq (n : Nat) (u : Word) (h : number u = n) :
    (drain n u).1.map number = (List.range n).reverse ∧
    (drain n u).2 + ones u = 2*n := by
  induction n generalizing u with
  | zero => simp [drain,zero_weight u h]
  | succ n ih =>
    have pos : 0 < number u := by omega
    have value := (pred_value u).2 pos
    rw [h,Nat.succ_sub_one] at value
    obtain ⟨order,cost⟩ := ih _ value
    have := pred_potential u pos
    simp only [drain,List.map_cons,order,value,List.range_succ,List.reverse_append,
      List.reverse_singleton,List.singleton_append]
    exact ⟨trivial,by omega⟩

theorem drain_width (n : Nat) (u : Word) :
    ∀ x ∈ (drain n u).1, x.length = u.length := by
  induction n generalizing u with
  | zero => simp [drain]
  | succ n ih =>
    intro x h
    simp only [drain,List.mem_cons] at h
    rcases h with rfl|e
    · exact (pred_cost u).1
    · exact (ih _ _ e).trans (pred_cost u).1

def visits (n : Nat) := (Header.build n).visits

theorem down_visits (n : Nat) :
    (drain n (Header.build n).digits).2 = visits n := by
  have h := (drain_eq _ _ (value_build n)).2
  have := visits_exact n
  unfold visits
  omega

theorem visits_le (n : Nat) : visits n ≤ 2*n := by
  have := visits_exact n
  unfold visits
  omega

theorem descending (n : Nat) :
    (drain n (Header.build n).digits).1.map number = (List.range n).reverse :=
  (drain_eq _ _ (value_build n)).1

end ATL.Encoding.Listed.Wire.Pull.Radix
