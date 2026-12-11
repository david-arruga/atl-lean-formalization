import ATL.Model.NumberedArena

namespace ATL.FiniteCGS
variable {k q p : Nat} (S : FiniteCGS k q p)

/-- Outside the guard every joint move loops at its source. States, labels and
available moves are unchanged, including at a target that violates the guard. -/
def stopOutside (P : Fin q → Bool) : FiniteCGS k q p :=
  { S with transition := fun s j => if P s then S.transition s j else s }

/-- Guarded strong until reduces to eventual reachability on the stopped game. -/
theorem stoppedReach_iff (A : Fin k → Prop) (P : Fin q → Bool) (T : Fin q → Prop) (s : Fin q) :
    (S.stopOutside P).toModel.reachUntil A (fun _ => True) T s ↔
      S.toModel.reachUntil A (fun t => P t = true) T s := by
  let B := (S.stopOutside P).toModel
  have next (t : Fin q) (j : (a : Fin k) → Fin (S.moveCount t a)) :
      B.next t j = (if P t then S.toModel.next t j else t) := rfl
  constructor
  · apply B.reachUntil_induction A (fun _ => True) T
      (S.toModel.reachUntil A (fun t => P t = true) T)
    rintro t (hit | ⟨_, m, all⟩)
    · exact (S.toModel.reachUntil_unfold ..).mpr (.inl hit)
    · by_cases keep : P t = true
      · apply (S.toModel.reachUntil_unfold ..).mpr
        refine .inr ⟨keep, m, fun j hj => ?_⟩
        have eq : B.next t j = S.toModel.next t j := (next t j).trans (if_pos keep)
        exact eq ▸ all j hj
      · obtain ⟨j, hj⟩ := B.exists_completion A t m
        have eq : B.next t j = t := (next t j).trans (if_neg keep)
        exact eq ▸ all j hj
  · apply S.toModel.reachUntil_induction A (fun t => P t = true) T
      (B.reachUntil A (fun _ => True) T)
    rintro t (hit | ⟨keep, m, all⟩)
    · exact (B.reachUntil_unfold ..).mpr (.inl hit)
    · apply (B.reachUntil_unfold ..).mpr
      refine .inr ⟨trivial, m, fun j hj => ?_⟩
      have eq : B.next t j = S.toModel.next t j := (next t j).trans (if_pos keep)
      exact eq.symm ▸ all j hj

@[simp] theorem stopOutside_transitionCount (P : Fin q → Bool) :
    (S.stopOutside P).transitionCount = S.transitionCount := rfl

variable (A : Fin k → Prop) [DecidablePred A]

/-- Decide strong until by running indexed reachability once on the stopped game. -/
def numberedUntil (P T : Fin q → Bool) (s : Fin q) : Bool :=
  (S.stopOutside P).numberedReach A T s

theorem numberedUntil_correct (P T : Fin q → Bool) (s : Fin q) :
    S.numberedUntil A P T s = true ↔ S.toModel.reachUntil A (fun t => P t = true)
      (fun t => T t = true) s :=
  ((S.stopOutside P).numberedReach_correct A T s).trans (S.stoppedReach_iff A P _ s)

/-- Event bounds for the stopped arena, in units of original table entries. -/
theorem numberedUntil_work (P : Fin q → Bool)
    (owner target : (S.stopOutside P).ArenaId A → Bool) :
    let edges := (S.stopOutside P).numberedEdges A
    let r := Attractor.Indexed.solve edges owner target
    Attractor.Indexed.visits (Attractor.Indexed.build edges) r.expanded ≤ 2 * S.transitionCount ∧
      r.pops ≤ 4 * S.transitionCount :=
  (S.stopOutside P).numberedReach_work A owner target

end ATL.FiniteCGS
