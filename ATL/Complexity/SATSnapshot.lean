import ATL.Complexity.SATBuildTypes

/-! A processed cell stores both the old and the next bit. The first
unprocessed cell identifies the current subset without a second index. -/
namespace ATL.Complexity.SATSnapshot
open Encoding SATCanvas SATTypeBits SATTableCounter

abbrev Digit := Symbol 16

def pair (b c : Bool) : Digit :=
  .work (if b then (if c then 3 else 2) else (if c then 1 else 0))

def old : Digit → Bool
  | .input b => b
  | .work k => decide (2 ≤ k.val)
  | _ => false

def fresh : Digit → Bool
  | .work k => k.val % 2 == 1
  | _ => false

def marked : Digit → Bool
  | .work _ => true
  | _ => false

theorem unpack (b c : Bool) :
    old (pair b c) = b ∧ fresh (pair b c) = c ∧ marked (pair b c) = true := by
  cases b <;> cases c <;> decide

def digit (v d : Word) (j : Nat) : Digit :=
  match v[j]? with
  | none => .blank
  | some b => match d[j]? with
    | none => .input b
    | some c => pair b c

def bank (v d : Word) : Ink := fun i =>
  if i ≤ -4 then digit v d (-4-i).toNat else .blank

theorem empty (v : Word) : bank v [] = bits v := by
  funext i
  simp only [bank,bits,digit]
  split <;> cases v[(-4-i).toNat]? <;> rfl

theorem atCell (v d : Word) (j : Nat) : bank v d (cell j) = digit v d j := by
  rw [bank,if_pos (by unfold cell; omega),show (-4-cell j).toNat = j by unfold cell; omega]

theorem snapshot (v d : Word) (j : Nat) (h : j < v.length) :
    old (bank v d (cell j)) = v[j] := by
  rw [atCell,digit,List.getElem?_eq_getElem h]
  cases d[j]? with
  | none => rfl
  | some c => exact (unpack _ c).1

theorem processed (v d : Word) (j : Nat) (le : d.length ≤ v.length) (h : j < d.length) :
    bank v d (cell j) = pair (v[j]'(by omega)) d[j] := by
  rw [atCell,digit,List.getElem?_eq_getElem (by omega : j < v.length),List.getElem?_eq_getElem h]

theorem cursor (v d : Word) (h : d.length < v.length) :
    bank v d (cell d.length) = .input v[d.length] := by
  rw [atCell,digit,List.getElem?_eq_getElem h,List.getElem?_eq_none (Nat.le_refl _)]

theorem append (v d : Word) (b : Bool) (h : d.length < v.length) :
    bank v (d ++ [b]) = put (bank v d) (cell d.length) (pair v[d.length] b) := by
  funext i
  unfold put
  split
  · subst i
    rw [atCell,digit,List.getElem?_eq_getElem h,List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rename_i ne
    unfold bank digit
    split
    · rename_i le
      by_cases lt : (-4-i).toNat < d.length
      · rw [List.getElem?_append_left lt]
      · unfold cell at ne
        rw [List.getElem?_eq_none (by simp; omega : (d ++ [b]).length ≤ (-4-i).toNat),
          List.getElem?_eq_none (by omega : d.length ≤ (-4-i).toNat)]
    · rfl

end ATL.Complexity.SATSnapshot
