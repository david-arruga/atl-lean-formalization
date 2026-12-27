import ATL.Complexity.ATSStack

/-! A synchronous stack step is a radius-one rule on columns indexed
by depth. At the top, `none` for the preceding column distinguishes a
push from shifting an empty letter at positive depth. -/
namespace ATL.Complexity.ATSStack
variable {Q K A : Type}

def emptyCol : Column K A := fun _ => none

def before (s : Stacks K A) : Nat → Option (Column K A)
  | 0 => none
  | i+1 => some (col s i)

def shift (es : Edits K A) (prev : Option (Column K A))
    (cur next : Column K A) : Column K A :=
  fun k => match es k with
  | .stay => cur k
  | .pop => next k
  | .push x => match prev with
    | none => some x
    | some p => p k
  | .replace x => match prev with
    | none => some x
    | some _ => cur k

theorem shift_col (es : Edits K A) (s : Stacks K A) (i : Nat) :
    shift es (before s i) (col s i) (col s (i+1)) = col (edit es s) i := by
  funext k
  cases h : es k <;> cases i <;>
    simp [shift,h,before,col,edit,Op.act,List.getElem?_tail]

theorem tops_eq (s : Stacks K A) : tops s = col s 0 := by
  funext k
  exact List.head?_eq_getElem?

def Fits (s : Stacks K A) (l : Nat) := ∀ k, (s k).length ≤ l

theorem Fits.edit {s : Stacks K A} {l : Nat} (h : Fits s l) (es : Edits K A) :
    Fits (edit es s) (l+1) := by
  intro k
  have := h k
  cases e : es k <;> simp [ATSStack.edit,e,Op.act] <;> omega

theorem Fits.endCol {s : Stacks K A} {l : Nat} (h : Fits s l) {i : Nat}
    (hi : l ≤ i) : col s i = emptyCol := by
  funext k
  exact List.getElem?_eq_none (Nat.le_trans (h k) hi)

namespace Program
variable (P : Program Q K A)

def fromBit (b : Bool) : Column K A := fun k => (P.input k).map fun f => f b

theorem initial_col (w : List Bool) (i : Nat) :
    col (P.initial w).stacks i = (w[i]?.map P.fromBit).getD emptyCol := by
  funext k
  simp only [col,initial]
  cases e : P.input k <;> cases f : w[i]? <;> simp [fromBit,emptyCol,e,f]

theorem initial_fits (w : List Bool) : Fits (P.initial w).stacks (max w.length 1) := by
  intro k
  cases e : P.input k <;> simp [initial,e] <;> omega

end Program
end ATL.Complexity.ATSStack
