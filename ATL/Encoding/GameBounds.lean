import ATL.Encoding.GameInput
import ATL.Model.FiniteMoveArena

/-! Relate the word length to the explicit transition count, retaining
multiplicity even for tables with a single repeated destination. -/
namespace ATL.Encoding.GameBounds
open FiniteCGS

variable {k p q : Nat} {w : Word} {x : GameInput}

theorem sum_mono {α : Type} (l : List α) (f g : α → Nat) (le : ∀ i, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (le i) ih

theorem one_le_sum {α : Type} (l : List α) (f : α → Nat) {i : α} (h : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

theorem product_eq (d : Menus k) :
    actionProduct (fun i => (d i).val) = entries d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [actionProduct,entries,Nat.mul_comm,← ih]; rfl

theorem count_eq (x : GameInput) :
    x.game.transitionCount =
    ((List.finRange x.states.val).map fun s => entries (x.rows s).menus).sum := by
  simp only [transitionCount,GameInput.game,product_eq]

theorem row_le (y : GameRow k p q) : entries y.menus ≤ y.size := by
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (indexWidth_pos q)) (Nat.le_add_left ..)

theorem state_le (x : GameInput) : x.states.val ≤ x.game.transitionCount := by
  rw [count_eq]
  apply Nat.le_trans (Nat.le_of_eq (show x.states.val = (List.finRange x.states.val).length from List.length_finRange.symm))
  generalize List.finRange x.states.val = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons s l ih =>
    rw [List.length_cons,Nat.add_comm]
    exact Nat.add_le_add (entries_pos (x.rows s).menus) ih

theorem joint (x : GameInput) :
    x.players.val + x.atoms.val + x.states.val + 3 + indexWidth x.states.val +
      x.game.transitionCount + x.formula.payloadBits (indexWidth x.atoms.val) ≤
      (encodeGame x).length := by
  rw [encodeGame_length,count_eq]
  have h := sum_mono (List.finRange x.states.val)
    (fun s => entries (x.rows s).menus) (fun s => (x.rows s).size) (fun s => row_le _)
  omega

structure Fits (x : GameInput) (n : Nat) : Prop where
  players : x.players.val ≤ n
  atoms : x.atoms.val ≤ n
  states : x.states.val ≤ n
  transitions : x.game.transitionCount ≤ n
  payload : x.formula.payloadBits (indexWidth x.atoms.val) ≤ n
  nodes : 3 * x.formula.decode.nodeCount ≤ n

theorem decoded (h : decodeGame w = some x) : Fits x w.length := by
  rw [(decodeGame_iff ..).mp h]
  have size := joint x
  have nodes := nodes_le_payload x.formula (indexWidth x.atoms.val)
  constructor <;> omega

theorem local_entries (x : GameInput) (s : Fin x.states.val) :
    entries (x.rows s).menus ≤ x.game.transitionCount := by
  rw [count_eq]
  exact one_le_sum _ (fun j => entries (x.rows j).menus) (List.mem_finRange s)

end ATL.Encoding.GameBounds
