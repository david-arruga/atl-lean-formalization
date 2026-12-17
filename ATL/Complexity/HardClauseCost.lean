import ATL.Complexity.HardFieldCost

/-! Machine tables contribute two bounded folds. The movement rule
has exactly three branches, independently of the address width. -/
namespace ATL.Complexity.HardClauseCost
open HardLogic HardNames HardField HardTriple HardRules ClaimGame
variable {p n a : Nat} (b r : Nat)
local notation "B" => (b+20)
local notation "Q" => (r*B)
local notation "U" => (r*Q)
open HardFold HardFieldCost

theorem length {α : Type} {k : Nat} (c : Numbering α k) :
    (enumerate c).length = k := by simp [enumerate]

theorem familyBits (N : Names n a p) (v : Triple n a) :
    (family N v).payloadBits b ≤ 6*B := by
  simp only [family,child,ex,ax,both,CTL.Formula.payloadBits]
  omega

variable (M : Machine n a) (N : Names n a p) (hr : 1 ≤ r)
include hr

theorem table (hc : cellCount n a ≤ r) (ht : tripleCount n a ≤ r) :
    (localCheck M N).payloadBits b ≤ 13*U := by
  apply all_bound b r _ _ _ 10 Q (by rw [length]; exact hc) hr (levels b r hr).1
  intro x _
  have bound : (produces M N x).payloadBits b ≤ 9*Q := by
    apply any_bound b r _ _ _ 6 B _ hr (Nat.le_refl _) (fun v _ => familyBits b N v)
    exact Nat.le_trans (List.length_filter_le ..) (by rw [length]; exact ht)
  have := (levels b r hr).1
  simp only [imp,CTL.Formula.payloadBits]
  omega

theorem unique (hc : cellCount n a ≤ r) :
    (oneHot N).payloadBits b ≤ 7*U := by
  have l : (enumerate (cells n a)).length ≤ r := by rw [length]; exact hc
  apply any_bound b r _ _ _ 4 Q l hr (levels b r hr).1
  intro x _
  exact all_bound b r _ _ _ 1 B l hr (Nat.le_refl _) (fun _ _ => lit b _ _)

theorem finalCell (hs : 3+a ≤ r) (hn : n ≤ r) :
    (accepting M N).payloadBits b ≤ 7*U := by
  apply any_bound b r _ _ _ 4 Q (by rw [length]; exact hs) hr (levels b r hr).1
  intro x _
  apply any_bound b r _ _ _ 1 B _ hr (Nat.le_refl _)
  · intro _ _
    simp only [CTL.Formula.payloadBits,Nat.one_mul]
    omega
  · exact Nat.le_trans (List.length_filter_le ..) (by simpa using hn)

theorem offsets (d : Nat) (hd : d+2 ≤ r) :
    (movement N d).payloadBits b ≤ 115*U := by
  unfold movement
  apply Nat.le_trans (conjunction b _ _ _ (37*U)
    (fun t _ => move b r hr N.place d hd (N.tag t) t))
  rw [length]
  have := levels b r hr
  omega

end ATL.Complexity.HardClauseCost
