import ATL.Complexity.TokenBranch

/-! The auxiliary unary header shifts the player and atom counts
to the second and third positions respectively. -/
namespace ATL.Complexity.TokenLeaf
open Encoding Block Skip DecisionSeq TapeReader TokenCall

abbrev maskTM := AlphabetLift.extend 5 (CountControl.machine false)
def dummy : Positive := ⟨1,by decide⟩

theorem atom (k p : Positive) :
    Spec k p (action AtomReader.machine 0) [false,false,false]
      (body (dropValue (index p.val)) 0) cost := by
  intro g w j a room
  have x := AtomReader.reads dummy k p (g ++ [false,false]) w
  have e : FieldGap.headers dummy k p ++ (g ++ [false,false]) ++ [false] = a := by
    simp [a,headWord,dummy]
  dsimp only at x
  rw [e] at x
  exact payload x (by decide) room

theorem bool (k p : Positive) (tag : Word) (d : Nat) (le : d ≤ 2) :
    Spec k p (action (stop 8 true) d) tag (body some d) cost := by
  intro g w j a room
  have x : Reads (stop 8 true) (a ++ w) a.length (some w) (AtomReader.cost (a ++ w).length) :=
    success (u := a) (r := w) rfl (Nat.le_refl _) (Nat.zero_le _) (stopped ..)
  exact payload (f := some) x le room

theorem mask (k p : Positive) (tag : Word) (d : Nat) (le : d ≤ 2) :
    Spec k p (action maskTM d) tag (body (RowScan.mask k.val) d) cost := by
  intro g w j a room
  have x := WideRow.lift (RowFields.mask dummy k (positive.bits p ++ (g ++ tag)) w)
  have e : positive.bits dummy ++ (positive.bits k ++ (positive.bits p ++ (g ++ tag))) = a := by
    simp [a,headWord,FieldGap.headers,GameHeaders.bits,dummy]
  rw [e] at x
  have lt : RowFields.delay (a ++ w).length ≤ AtomReader.cost (a ++ w).length := by
    apply Nat.mul_le_mul (by decide)
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact payload (mono x lt) le room

end ATL.Complexity.TokenLeaf
