import ATL.Encoding.ArrivalCommonRadixCall

/-! Finite physical dispatch and exact first halt on a prepared stream. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
open Stack Pipeline.Finite

noncomputable instance : Cover PC where
  all := [.fetch,.literal,.pad,.read,.digit,.clear,.erase,.collect,.reverse,
    .done] ++ Cover.all.map PC.call
  mem := by
    intro q
    cases q with
    | call q => exact List.mem_append_right _ (unary_mem _ q)
    | _ => simp

noncomputable instance : Cover (Local.Phase PC) where
  all := Cover.all.map Local.Phase.fetch ++ applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

theorem finite : ∃ phases : List (Local.Phase PC), ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

def stoppedAt (q : PC) (r v : Word) : Local.State PC :=
  ⟨q,{ uniform [] with usedPlayer := r, out := v }⟩

theorem reverse (o v : Word) :
    Local.run machine o.length (stoppedAt .reverse o v) =
      stoppedAt .reverse [] (o.reverse ++ v) := by
  induction o generalizing v with
  | nil => rfl
  | cons b o ih =>
    rw [List.length_cons,Local.run]
    change Local.run machine o.length (stoppedAt .reverse o (b::v)) = _
    rw [ih]
    simp [List.append_assoc]

def steps (cs : List Command) := total cs + 1 + (cs.flatMap bits).length + 1

def boot (cs : List Command) := waiting (cs.flatMap code) []

def result (v : Word) := stoppedAt .done [] v

theorem complete (cs : List Command) :
    Local.run machine (steps cs) (boot cs) = result (cs.flatMap bits) ∧
    ∀ t, machine.final (Local.run machine t (boot cs)).pc = true ↔ steps cs ≤ t := by
  apply Local.halt machine (y := stoppedAt .reverse [] (cs.flatMap bits))
  · have h := many [] [] cs
    simp only [List.append_nil] at h
    rw [Local.add,Local.add machine (total cs),boot,h]
    have f := reverse (cs.flatMap bits).reverse []
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at f
    exact f
  · rfl
  · rfl
  · rfl

theorem physical (cs : List Command) (v : Word) (e : cs.flatMap bits = v) :
    Local.after machine (2*steps cs) (Local.install (boot cs)) = Local.install (result v) ∧
    ∀ t, Local.stopped machine (Local.after machine t (Local.install (boot cs))).phase =
      true ↔ 2*steps cs ≤ t := by
  subst v
  exact Local.physical machine (complete cs)

end ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
