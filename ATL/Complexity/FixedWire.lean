import ATL.Complexity.FixedMask

/-! Mask width changes the modal prefixes only. Boolean subtrees can
use the original atom, counter and input-row writers unchanged. -/
namespace ATL.Complexity.FixedWire
open Encoding FixedMask HardLogic HardDeadline HardCompose HardField
variable {p : Nat} (r : Nat)

def wire (f : F p) := putTree (widen r f) []
def axBits := [false,true,true] ++ List.replicate r false
def agBits := [true,false,false] ++ List.replicate r false

theorem ax_bits (f : F p) : wire r (ax f) = axBits r ++ wire r f := by
  simp [wire,ax,widen,putTree,axBits]

theorem ag_bits (f : F p) : wire r (ag f) = agBits r ++ wire r f := by
  simp [wire,ag,widen,putTree,agBits]

theorem alt_bits (f g : F p) :
    wire r (.disj f g) = orBits ++ (wire r f ++ wire r g) := by
  unfold wire
  rw [← putTree_append,List.nil_append]
  rfl

theorem inv_bits (f : F p) : wire r (.neg f) = negBits ++ wire r f := rfl

theorem pair_bits (f g : F p) :
    wire r (both f g) = HardDeadlineWord.lead ++ wire r f ++ negBits ++ wire r g := by
  simp only [both,inv_bits,alt_bits,List.append_assoc]
  rfl

theorem arrow_bits (f g : F p) :
    wire r (imp f g) = orBits ++ negBits ++ wire r f ++ wire r g := by
  simp only [imp,inv_bits,alt_bits,List.append_assoc]

def Plain : F p → Prop
  | .atom _ => True
  | .neg f => Plain f
  | .disj f g => Plain f ∧ Plain g
  | _ => False

theorem plain {f : F p} (h : Plain f) : wire r f = tree f := by
  induction f with
  | atom => rfl
  | neg f ih => rw [inv_bits,ih h]; rfl
  | disj f g ih jh =>
    rw [alt_bits,ih h.1,jh h.2]
    unfold tree
    rw [← putTree_append,List.nil_append]
    rfl
  | _ => contradiction

theorem fold {α : Type} (b : Fin p) (xs : List α) (f : α → F p) :
    Plain (every b xs f) ↔ ∀ x ∈ xs, Plain (f x) := by
  induction xs with
  | nil => simp [every,top,Plain]
  | cons x xs ih =>
    change Plain (both (f x) (every b xs f)) ↔ _
    simp [both,Plain,ih]

theorem lit (b : Fin p) (v : Bool) : Plain (literal b v) := by
  cases v <;> simp [literal,Plain]

end ATL.Complexity.FixedWire
