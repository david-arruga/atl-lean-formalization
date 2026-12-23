import ATL.Encoding.ArrivalCommonFinite

/-! The finite product construction includes every nested return
address and every operation retained between fetch and commit. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline.Finite
open Stack

noncomputable instance [Cover α] : Cover (Bank α) where
  all := Cover.all.map Bank.mk
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
    |> applyAll |> applyAll |> applyAll |> applyAll
  mem := by
    intro x
    cases x
    iterate 14 apply apply_mem
    exact unary_mem _ _

noncomputable instance [Cover α] : Cover (Scanner.Bank α) where
  all := Cover.all.map Scanner.Bank.mk
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
    |> applyAll |> applyAll
  mem := by
    intro x
    cases x
    iterate 12 apply apply_mem
    exact unary_mem _ _

noncomputable instance [Cover α] : Cover (Feed.Aux α) where
  all := Cover.all.map Feed.Aux.mk
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
    |> applyAll |> applyAll |> applyAll |> applyAll
  mem := by
    intro x
    cases x
    iterate 9 apply apply_mem
    exact unary_mem _ _

noncomputable instance [Cover α] : Cover (RowMachine.Deck α) where
  all := Cover.all.map RowMachine.Deck.mk
    |> applyAll |> applyAll |> applyAll |> applyAll |> applyAll
  mem := by
    intro x
    cases x
    iterate 5 apply apply_mem
    exact unary_mem _ _

noncomputable instance [Cover α] : Cover (Engine.Deck α) where
  all := Cover.all.map Engine.Deck.mk
    |> applyAll
  mem := by
    intro x
    cases x
    iterate 1 apply apply_mem
    exact unary_mem _ _

noncomputable instance : Cover (RowMachine.PC) where
  all := [.labels,.reverse,.duplicate,.erase,.clear,.done] ++
    Cover.all.map RowMachine.PC.generate ++
    Cover.all.map RowMachine.PC.tag ++
    Cover.all.map RowMachine.PC.emit
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Feed.PC) where
  all := [.next,.labels,.mask,.width,.restore,.player,.digit,.copy,
    .back,.erase,.move,.reset,.dest,.done,.fault] ++
    Cover.all.map Feed.PC.invoke
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Census.PC) where
  all := [.next,.labels,.mask,.dest,.take,.restore,.rewind,.rows,.done,.fault] ++
    Cover.all.map Census.PC.menu
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Prime.PC) where
  all := [.done] ++
    Cover.all.map Prime.PC.source ++
    Cover.all.map Prime.PC.count ++
    Cover.all.map Prime.PC.target ++
    Cover.all.map Prime.PC.address
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Pilot.PC) where
  all := [.players,.atoms,.states,.point,.restore,.done,.fault] ++
    Cover.all.map Pilot.PC.width
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Engine.PC) where
  all := [.rows,.refs,.done] ++
    Cover.all.map Engine.PC.pilot ++
    Cover.all.map Engine.PC.prime ++
    Cover.all.map Engine.PC.preamble ++
    Cover.all.map Engine.PC.feed
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Scanner.PC) where
  all := [.rows,.rewind,.flush,.done] ++
    Cover.all.map Scanner.PC.labels ++
    Cover.all.map Scanner.PC.restoreLabels ++
    Cover.all.map Scanner.PC.players ++
    Cover.all.map Scanner.PC.test ++
    Cover.all.map Scanner.PC.outer ++
    Cover.all.map Scanner.PC.proposals ++
    Cover.all.map Scanner.PC.inner ++
    Cover.all.map Scanner.PC.targets ++
    Cover.all.map Scanner.PC.bits ++
    Cover.all.map Scanner.PC.reset ++
    Cover.all.map Scanner.PC.restorePlayers
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

noncomputable instance : Cover (Writer.PC) where
  all := [.players,.labels,.states,.keys,.saveCount,.saveWidth,.point,.refs,.copy,.reset,
    .clear,.restore,.dispatch,.collect,.reverse,.done] ++
    Cover.all.map Writer.PC.scan ++
    applyAll (Cover.all.map Writer.PC.gauge)
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,applyAll,List.mem_flatMap,Cover.mem]

noncomputable instance : Cover (Engine.Phase) where
  all := Cover.all.map Engine.Phase.fetch ++
    applyAll (Cover.all.map Engine.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

noncomputable instance : Cover (Local.Phase Writer.PC) where
  all := Cover.all.map Local.Phase.fetch ++
    applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

noncomputable instance : Cover (Scanner.Phase) where
  all := Cover.all.map Scanner.Phase.fetch ++
    applyAll (Cover.all.map Scanner.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

end ATL.Encoding.Listed.Forward.Common.Pipeline.Finite
