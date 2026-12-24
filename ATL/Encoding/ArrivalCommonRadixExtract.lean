import ATL.Encoding.ArrivalCommonRadixOriginal

/-! The first halt now starts on the exact bare source prefix. The
clock includes the signature, both width computations, the census,
all row programs, the table scans and the final reversal. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Extract
open Stack Pipeline.Finite

noncomputable instance : Cover (Local.Phase PC) where
  all := Cover.all.map Local.Phase.fetch ++ applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

theorem finite : ∃ phases : List (Local.Phase PC), ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

variable (g : Bare.Game) (u : Word)

def steps := preparation (Bare.attach g) + Driver.steps (Bare.attach g) + 1
def result : Local.State PC := ⟨.done,place (Driver.result (Bare.attach g) u).data⟩

theorem complete :
    Local.run prog (steps g) (boot (Bare.bits g ++ u)) = result g u ∧
    ∀ j, prog.final (Local.run prog j (boot (Bare.bits g ++ u))).pc = true ↔ steps g ≤ j := by
  apply Local.halt prog (y := directory (Driver.result (Bare.attach g) u))
  · rw [bare,Local.add,prepared,Local.segment _ _ directory directoryStep (Driver.complete _ _)]
  · rfl
  · rfl
  · rfl

theorem physical :
    let z := Local.install (boot (Bare.bits g ++ u))
    let t := 2*steps g
    Source.extract (Bare.bits g ++ u) = some ((result g u).data.dst,(result g u).data.right) ∧
    Local.after prog t z = Local.install (result g u) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j :=
  ⟨Source.extract_eq g u,Local.physical prog (complete g u)⟩

theorem interface :
    (result g u).data.dst = (Source.allRows (Bare.attach g)).flatMap RadixRow.code ∧
    (result g u).data.right = u := ⟨rfl,rfl⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Extract
