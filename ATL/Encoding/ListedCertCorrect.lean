import ATL.Encoding.ListedCertificate

/-! MC-011. The verifier characterizes membership for a designated
state on valid ATSs. A successful witness is a vector of natural
positions, checked against the actual menu lengths. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable (x : Source) (ok : x.Valid) (s : Fin x.states.val)
    (c : Fin x.players.val → Bool) (u : Fin x.states.val → Bool)

theorem outcome (j : (x.rows s).Profile) (t : Fin x.states.val) :
    (possibleNext (x.rows s) c (values (d:=(x.rows s).menus) j) t).out = true ↔
      (x.system ok).toModel.moveOutcome (fun a => c a = true) s (fun a _ => j a) t := by
  let M := x.system ok
  let C := fun a => c a = true
  let m : M.Proposal C s := fun a _ => j a
  refine Iff.trans ?_ ((M.response_supported C s m t).symm.trans (M.response_iff C s m t))
  rw [possibleNext,every_spec]
  constructor
  · intro h
    exact ⟨fun a ha => ((probe_spec _ c j t a).mp (h a)).1 ha,
      fun a => ((probe_spec _ c j t a).mp (h a)).2⟩
  · rintro ⟨f,g⟩ a
    exact (probe_spec _ c j t a).mpr ⟨fun h => f a h,g a⟩

theorem correct :
    (∃ w, (verify (x.rows s) c u w).out = true) ↔
      (x.system ok).toModel.cpre (fun a => c a = true) (fun t => u t = true) s := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨l,f⟩ := (accepted _ _ _ _).mp h
    let j : (x.rows s).Profile := fun a => ⟨w a,l a⟩
    refine ⟨fun a _ => j a,fun y e => f _ ?_⟩
    exact (outcome x ok s c j _).mpr ⟨y,e,rfl⟩
  · rintro ⟨m,h⟩
    obtain ⟨j,e⟩ := (x.system ok).toModel.exists_completion _ s m
    refine ⟨fun a => (j a).val,(accepted _ _ _ _).mpr ⟨fun a => (j a).isLt,?_⟩⟩
    intro t v
    obtain ⟨y,f,rfl⟩ := (outcome x ok s c j t).mp v
    exact h y (fun a ha => (f a ha).trans (e a ha))

end ATL.Encoding.Listed.Certificate
