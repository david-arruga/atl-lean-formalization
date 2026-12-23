import ATL.Encoding.RelationStackSweep
import ATL.Complexity.ConfigurationBound

/-! Explicit finite codes for all control, stack and temporary data.
Sizes depend on the controller and the number of lanes only. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward.Stack
variable {I Q A : Type} {q i n : Nat}

def bitCode : Numbering Bool 2 :=
  (Numbering.unit.sum Numbering.unit).transport
    (fun b => if b then .inr () else .inl ())
    (fun s => match s with | .inl _ => false | .inr _ => true)
    (by intro b; cases b <;> rfl) (by rintro (_|_) <;> rfl)

def optionCode (c : Numbering A n) : Numbering (Option A) (1+n) :=
  (Numbering.unit.sum c).transport
    (fun s => match s with | none => .inl () | some a => .inr a)
    (fun s => match s with | .inl _ => none | .inr a => some a)
    (by intro a; cases a <;> rfl) (by rintro (_|_) <;> rfl)

def opCode : Numbering Op 4 :=
  (bitCode.sum bitCode).transport
    (fun s => match s with | .keep => .inl false | .pop => .inl true | .push b => .inr b)
    (fun s => match s with | .inl false => .keep | .inl true => .pop | .inr b => .push b)
    (by intro a; cases a <;> rfl) (by rintro ((_ | _) | _) <;> rfl)

def lanes (idx : Numbering I i) (c : Numbering A n) : Numbering (I → A) (n^i) :=
  (c.tuple i).transport (fun f j => f (idx.decode j)) (fun g j => g (idx.encode j))
    (by intro f; funext j; simp) (by intro g; funext j; simp)

def codes (pc : Numbering Q q) (idx : Numbering I i) :
    DoubleSweep.Codes (Control Q I) (Column I) (Mark I)
      (q*(1+(((1+i)*4)^i*3^i))) (3^i) (2*(3^i*3^i)) :=
  let column := lanes idx (optionCode bitCode)
  let plan := lanes idx ((optionCode idx).prod opCode)
  ⟨pc.prod (optionCode (plan.prod column)),column,bitCode.prod (column.prod column)⟩

variable (D : Controller Q I)

def initialData (w : Word) : Data I :=
  fun i => w.filterMap (fun b => D.input b i)

/-- A lane starts either empty or with exactly one symbol per input bit.
Skipping individual bits would leave internal holes in the column layout. -/
def Aligned := ∀ i, (∀ b, D.input b i = none) ∨ ∀ b, (D.input b i).isSome

theorem initial_fits (w : Word) : fits (initialData D w) w.length :=
  fun _ => List.length_filterMap_le _ _

theorem input_column (ok : Aligned D) (w : Word) (j : Nat) :
    column (initialData D w) j = (w[j]?.map D.input).getD blank := by
  funext i
  change (initialData D w i)[j]? = _
  rcases ok i with no | yes
  · have e : initialData D w i = [] := by
      simp [initialData,no]
    rw [e]
    cases w[j]? <;> simp [blank,no]
  · have get : (initialData D w i)[j]? = w[j]?.bind (fun b => D.input b i) := by
      induction w generalizing j with
      | nil => simp [initialData]
      | cons a w ih =>
        obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (yes a)
        have eq : initialData D (a::w) i = b :: initialData D w i := by
          simp [initialData,h]
        rw [eq]
        cases j <;> simp [h,ih]
    rw [get]
    cases w[j]? <;> rfl

theorem input_eq (ok : Aligned D) (w : Word) :
    columns (initialData D w) 0 w.length = w.map D.input := by
  apply List.ext_getElem
  · simp [columns]
  · intro j h g
    simp [columns,input_column D ok,List.getElem?_eq_getElem (show j < w.length by simpa using g)]

theorem aligned_iff :
    Aligned D ↔ ∀ w : Word, columns (initialData D w) 0 w.length = w.map D.input := by
  refine ⟨input_eq D,fun h i => ?_⟩
  by_cases hole : ∃ a, D.input a i = none
  · obtain ⟨a,no⟩ := hole
    left
    intro b
    have e := congrArg (fun xs : List (Column I) => xs.head?.map (fun c => c i)) (h [a,b])
    cases eb : D.input b i with
    | none => rfl
    | some v => simp [columns,List.range',column,initialData,no,eb] at e
  · right
    intro b
    cases e : D.input b i with
    | none => exact False.elim (hole ⟨b,e⟩)
    | some v => rfl

end ATL.Encoding.Listed.Relation.StackSweep
