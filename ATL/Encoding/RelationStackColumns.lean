import ATL.Encoding.ArrivalStackModel
import ATL.Complexity.DoubleSweepTime

/-! Synchronous stack lanes. Each output chooses an old source or an
empty stack, then performs one operation. All reads precede all writes. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open Forward Stack
variable {I Q : Type}

abbrev Column (I : Type) := I → Option Bool
abbrev Data (I : Type) := I → Word
abbrev Plan (I : Type) := I → Option I × Op

def blank : Column I := fun _ => none

def select (p : Plan I) (v : Column I) : Column I :=
  fun i => (p i).1.bind v

def source (p : Plan I) (s : Data I) (i : I) : Word :=
  match (p i).1 with
  | none => []
  | some j => s j

def apply (p : Plan I) (s : Data I) : Data I :=
  fun i => update (p i).2 (source p s i)

def fits (s : Data I) (m : Nat) := ∀ i, (s i).length ≤ m

def column (s : Data I) (j : Nat) : Column I := fun i => (s i)[j]?

def columns (s : Data I) (j m : Nat) : List (Column I) :=
  (List.range' j m).map (column s)

theorem beyond {s : Data I} {m : Nat} (h : fits s m) {d : Nat} (le : m ≤ d) :
    column s d = blank := by
  funext i
  exact List.getElem?_eq_none (Nat.le_trans (h i) le)

theorem selected (p : Plan I) (s : Data I) (i : I) (j : Nat) :
    select p (column s j) i = (source p s i)[j]? := by
  unfold select source
  cases (p i).1 <;> simp [column]

theorem grows {s : Data I} {m : Nat} (h : fits s m) (p : Plan I) :
    fits (apply p s) (m+1) := by
  intro i
  have le : (source p s i).length ≤ m := by
    unfold source
    split
    · simp
    · apply h
  unfold apply
  cases (p i).2 <;> simp [update] <;> omega

def seed (p : Plan I) : Column I := fun i =>
  match (p i).2 with
  | .push b => some b
  | _ => none

def prev (p : Plan I) (s : Data I) : Nat → Column I
  | 0 => seed p
  | j+1 => select p (column s j)

def output (p : Plan I) (l v r : Column I) : Column I := fun i =>
  match (p i).2 with
  | .keep => v i
  | .push _ => l i
  | .pop => r i

theorem update_column (p : Plan I) (s : Data I) (j : Nat) :
    output p (prev p s j) (select p (column s j)) (select p (column s (j+1))) =
      column (apply p s) j := by
  funext i
  change _ = (update (p i).2 (source p s i))[j]?
  unfold output
  cases e : (p i).2 with
  | keep => exact selected p s i j
  | pop =>
    simp only [selected,update,List.getElem?_tail]
  | push b =>
    cases j with
    | zero => simp [prev,seed,e,update]
    | succ j => exact selected p s i j

end ATL.Encoding.Listed.Relation.StackSweep
