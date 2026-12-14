import ATL.Complexity.ClaimTable
import ATL.Model.FiniteMoveArena

/-! Exact counts for the explicit game, including repeated transitions. -/
namespace ATL.Complexity

namespace Numbering
variable {α β : Type} {m n : Nat}

def weight (c : Numbering α n) (f : α → Nat) :=
  (List.ofFn fun i => f (c.decode i)).sum

theorem weight_const (c : Numbering α n) (f : α → Nat) (k : Nat)
    (h : ∀ x, f x = k) : c.weight f = n*k := by
  have e : (List.ofFn fun _ : Fin n => k) = List.replicate n k := by
    simpa only [List.length_ofFn, List.finRange, List.map_ofFn, Function.comp_def]
      using (List.map_const' (l := List.finRange n) (b := k))
  simp only [weight,h,e,List.sum_replicate_nat]

theorem weight_sum (c : Numbering α m) (d : Numbering β n) (f : α ⊕ β → Nat) :
    (c.sum d).weight f =
      c.weight (fun x => f (.inl x)) + d.weight (fun y => f (.inr y)) := by
  unfold weight
  rw [List.ofFn_add, List.sum_append]
  congr 2
  · apply congrArg List.ofFn
    funext i
    simp [sum,i.isLt]
  · apply congrArg List.ofFn
    funext i
    simp [sum,show ¬m + i.val < m by omega]

end Numbering

namespace ClaimGame
open Numbering Encoding Circular
variable {n a H : Nat} (M : Machine n a) (G : Board n a H)

def entryCount (n a H : Nat) :=
  rootCount n a H + 2 + (claims n a H * tripleCount n a + challenges n a H * 3)

theorem row_product (s : Node n a H) :
    FiniteCGS.actionProduct (moves s) = menu s := by
  change moves s 0 * (moves s 1 * 1) = _
  cases s <;> simp [moves,owner]

theorem transition_count : (numbered M G).transitionCount = entryCount n a H := by
  unfold FiniteCGS.transitionCount
  change ((List.finRange (stateCount n a H)).map fun i =>
    FiniteCGS.actionProduct (moves ((states n a H).decode i))).sum = _
  simp only [row_product, List.finRange, List.map_ofFn, Function.comp_def]
  change (states n a H).weight menu = _
  unfold states
  dsimp only
  unfold Numbering.transport
  change (three.sum _).weight (fun x => menu (unpack x)) = _
  rw [weight_sum, weight_sum]
  congr 1
  rw [weight_const _ _ (tripleCount n a) (by rintro ⟨_,_,_⟩; rfl),
    weight_const _ _ 3 (by rintro ⟨_,_,_⟩; rfl)]

theorem row_size (j : Fin (stateCount n a H)) :
    ((input M G).rows j).size =
      4 + FiniteCGS.actionProduct ((numbered M G).moveCount j) *
        (1 + indexWidth (stateCount n a H)) := by
  let s := (states n a H).decode j
  change 1 + (moves s 0 + 1 + (moves s 1 + 1 + 0)) +
    ((1 * moves s 1) * moves s 0) * indexWidth (stateCount n a H) =
      4 + FiniteCGS.actionProduct (moves s) * _
  rw [row_product]
  have sum : moves s 0 + moves s 1 = menu s + 1 := by
    cases s <;> simp [moves,owner,Nat.add_comm]
  have prod : moves s 1 * moves s 0 = menu s := by
    cases s <;> simp [moves,owner]
  rw [Nat.one_mul,prod,Nat.mul_add,Nat.mul_one]
  omega

private theorem sum_rows {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun x => 4 + f x * k)).sum = 4 * xs.length + (xs.map f).sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.mul_succ]
    omega

/-- State and menu headers are unary. The fixed tree occupies 23 bits. -/
theorem word_length :
    let q := stateCount n a H
    let m := entryCount n a H
    (encodeGame (input M G)).length =
      29 + 5*q + indexWidth q + m * (1 + indexWidth q) := by
  dsimp only
  rw [encodeGame_length]
  change 2 + 1 + (1+1) + (stateCount n a H + 1) + indexWidth (stateCount n a H) +
    ((List.finRange (stateCount n a H)).map (fun i : Fin (stateCount n a H) => ((input M G).rows i).size)).sum + 23 = _
  simp only [row_size]
  rw [sum_rows, List.length_finRange, ← transition_count M G]
  unfold FiniteCGS.transitionCount
  omega

end ClaimGame
end ATL.Complexity
