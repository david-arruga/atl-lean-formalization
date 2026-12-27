import ATL.Complexity.ATSFlagScan
import ATL.Complexity.ATSPrintVisit

/-! Outer scan of the packed flags. Labels and all three list boundaries
are handled by the finite control. Each action runs the inner ordinal
scanner on the same pair of source and output tracks. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSStack
open ATSPrintVisit (Track stacks)

inductive Control where
  | init | rows | labels | tag | bit | last | labelEnd
  | menus | actions | menuEnd | visit (q : ATSPrintVisit.Control) | done

instance : Listing Control where
  data := [.init,.rows,.labels,.tag,.bit,.last,.labelEnd,.menus,.actions,.menuEnd,.done] ++
    (Listing.data (A := ATSPrintVisit.Control)).map Control.visit
  mem i := by
    cases i with
    | visit q => exact List.mem_append_right _ (List.mem_map.mpr ⟨q,Listing.mem _,rfl⟩)
    | _ => simp

def cmd (q : Control) (a b : Op Bool) : Control × Edits Track Bool :=
  (q,fun | .src => a | .out => b | _ => .stay)

def instruction (q : Control) (x : Column Track Bool) : Control × Edits Track Bool :=
  match q with
  | .init => cmd .rows .stay (.push false)
  | .rows =>
    if (x .src).getD false then cmd .labels .pop .stay
    else cmd .done .pop .stay
  | .labels =>
    if (x .src).getD false then cmd .tag .pop (.push true)
    else cmd .labelEnd .pop (.push false)
  | .tag => cmd .bit .stay (.push true)
  | .bit => cmd .last .pop (.push ((x .src).getD false))
  | .last => cmd .labels .stay (.push true)
  | .labelEnd => cmd .menus .stay (.push true)
  | .menus =>
    if (x .src).getD false then cmd .actions .pop .stay
    else cmd .rows .pop (.push false)
  | .actions =>
    if (x .src).getD false then cmd (.visit ATSPrintVisit.program.start) .pop .stay
    else cmd .menuEnd .pop (.push false)
  | .menuEnd => cmd .menus .stay (.push true)
  | .visit h =>
    match ATSPrintVisit.program.answer h with
    | none =>
      let y := ATSPrintVisit.program.instruction h x
      (.visit y.1,y.2)
    | some _ => cmd .actions .stay .stay
  | .done => cmd .done .stay .stay

def program : Program Control Track Bool where
  start := .init
  answer
    | .done => some true
    | _ => none
  instruction := instruction
  input
    | .src => some id
    | _ => none

abbrev S := State Control Track Bool
def entry (xs : List Row) : S := ⟨program.start,stacks (bits xs) []⟩
def finish (xs : List Row) : S := ⟨.done,stacks [] (render xs).reverse⟩

theorem initial (xs : List Row) : program.initial (bits xs) = entry xs := by
  apply congrArg (State.mk Control.init)
  funext t
  cases t <;> simp [program,stacks]

end ATL.Complexity.ATSFlagScan
