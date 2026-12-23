import ATL.Encoding.ArrivalCommonStrideConvert

/-! First halt of the composite machine. An early halt during operand
preparation would persist into the live entry of the register loop. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Pipeline.Finite

noncomputable instance : Cover Job := ⟨[.blocks,.span,.origin,.gap],by intro j; cases j <;> simp⟩

noncomputable instance : Cover PC where
  all := applyAll (Cover.all.map PC.product) ++
    (applyAll (Cover.all.map PC.convert) ++ (.drain :: Cover.all.map PC.emit))
  mem := by
    intro q
    cases q with
    | product j c => exact List.mem_append_left _ (apply_mem (unary_mem _ j) c)
    | convert f c => exact List.mem_append_right _ (List.mem_append_left _ (apply_mem (unary_mem _ f) c))
    | drain => simp
    | emit c => exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (unary_mem _ c)))

noncomputable instance : Cover (Local.Phase PC) where
  all := Cover.all.map Local.Phase.fetch ++ applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

theorem finite : ∃ phases : List (Local.Phase PC), ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

def steps (p : Args) := prepare p + Stride.time p.n p.w (indexWidth p.domain)

theorem complete (p : Args) (hx : p.x < p.domain) (hy : p.y < p.domain) :
    Local.run prog (steps p) p.start = send ((target p).result (target p).word) ∧
    ∀ t, prog.final (Local.run prog t p.start).pc = true ↔ steps p ≤ t := by
  have c := Stride.complete p.n p.w (indexWidth p.domain) p.x p.y
  constructor
  · rw [steps,Local.add,prepared p hx hy,send_run]
    exact congrArg send c.1
  intro t
  by_cases h : prepare p ≤ t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Local.add,prepared p hx hy,send_run,steps,Nat.add_le_add_iff_left]
    exact c.2 i
  · constructor
    · intro e
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
      have r := prepared p hx hy
      rw [hi,Local.add,Local.fixed prog e] at r
      rw [r] at e
      contradiction
    · unfold steps; omega

theorem physical (p : Args) (hx : p.x < p.domain) (hy : p.y < p.domain) :
    Local.after prog (2*steps p) (Local.install p.start) =
      Local.install (send ((target p).result (target p).word)) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install p.start)).phase =
      true ↔ 2*steps p ≤ t :=
  Local.physical prog (complete p hx hy)

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
