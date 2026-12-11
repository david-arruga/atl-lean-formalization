import ATL.Satisfiability.Witness

/-! Semantic preservation of until and negated always witnesses by fixed-point
induction. Only the candidate family needs to be finite. -/
namespace ATL.TypeElimination.Voting.Eventuality
open InputFormula
variable {n p : Nat} {State : Type}

private abbrev owner (root : InputFormula n p) (i : Fin (slots root).length) :=
  ((slots root)[i.val]).1
private abbrev body (root : InputFormula n p) (i : Fin (slots root).length) :=
  ((slots root)[i.val]).2

private theorem slot_body_mem (root : InputFormula n p) (i : Fin (slots root).length) :
    body root i ∈ closure root := by
  have pair : (owner root i, body root i) ∈ slots root := List.getElem_mem ..
  exact closure_closed root _ ((mem_slots ..).mp pair) _ (by simp [obligations])

private theorem reach_direction (root : InputFormula n p) (c : Vector Bool n) (a b : InputFormula n p)
    (v : RootProfile root) :
    v ∈ directions root (.reach c a b) ↔ ∃ i : Fin (slots root).length,
      (slots root)[i.val] = (c, .until c a b) ∧ ∀ x : Fin n, c[x.val] = true → v x = .inl i := by
  simp [mem_directions, triggers, List.any_eq_true, List.mem_finRange]

/-- Every representation of a genuine until state passes the witness test
if every state of the model has a representative in the candidate family. -/
theorem reach_hasWitness (M : Model (Fin n) State (Fin p)) (root : InputFormula n p)
    (c : Vector Bool n) (a b : InputFormula n p) (rows : List (List (InputFormula n p)))
    (cover : ∀ t, ∃ i : Fin rows.length, Represents M t root rows[i.val])
    (s : State) (i : Fin rows.length) (rep : Represents M s root rows[i.val])
    (mem : InputFormula.until c a b ∈ rows[i.val]) :
    hasWitness root (.reach c a b) rows i = true := by
  classical
  let u := InputFormula.until c a b
  let e := Eventuality.reach c a b
  obtain ⟨hu, truth⟩ := (rep _).mp mem
  have inNext : .next c u ∈ closure root := closure_closed root _ hu _ (by simp [u, obligations])
  have inGoal : b ∈ closure root := closure_closed root _ hu _ (by simp [obligations])
  have inGuard : a ∈ closure root := closure_closed root _ hu _ (by simp [obligations])
  let Y (t : State) := M.Satisfies u.decode t ∧
    ∀ j : Fin rows.length, Represents M t root rows[j.val] → hasWitness root e rows j = true
  suffices done : Y s from done.2 i rep
  apply M.reachUntil_induction (members c) (M.Satisfies a.decode) (M.Satisfies b.decode) Y _ truth
  intro t step
  have ut : M.Satisfies u.decode t := by
    apply (M.reachUntil_unfold ..).mpr
    exact step.elim Or.inl (fun w => Or.inr ⟨w.1, M.cpre_mono _ (fun _ y => y.1) w.2⟩)
  refine ⟨ut, ?_⟩
  intro r parent
  have uc : e.claim ∈ rows[r.val] := (parent _).mpr ⟨hu, ut⟩
  apply (hasWitness_iff ..).mpr
  rcases step with hit | ⟨guard, force⟩
  · exact ⟨1, .leaf uc ((parent _).mpr ⟨inGoal, hit⟩)⟩
  · have nxt : stateType M t root (.next c u) := ⟨inNext,
        (M.satisfies_next_iff_cpre ..).mpr (M.cpre_mono _ (fun _ y => y.1) force)⟩
    have pendingHere : pending e rows[r.val] = true := by
      exact decide_eq_true ⟨(parent _).mpr ⟨inGuard, guard⟩, (parent _).mpr nxt⟩
    obtain ⟨ix, bound, atIx⟩ := List.getElem_of_mem ((mem_slots root c u).mpr inNext)
    let ix' : Fin (slots root).length := ⟨ix, bound⟩
    have nonempty : (directions root e).isEmpty = false := by
      have hv := (reach_direction root c a b (fun _ => .inl ix')).mpr
        ⟨ix', atIx, fun _ _ => rfl⟩
      cases h : directions root e <;> simp_all [e]
    have kids (v : RootProfile root) (hv : v ∈ directions root e) :
        ∃ j : Fin rows.length, Matches root rows[r.val] rows[j.val] v ∧ Witness root e rows rows.length j := by
      obtain ⟨k, slot, voted⟩ := (reach_direction ..).mp hv
      have own : owner root k = c := congrArg Prod.fst slot
      have operand : body root k = u := congrArg Prod.snd slot
      let T (l : Fin (slots root).length) (z : State) :=
        if l = k then Y z else stateType M z root (body root l)
      have norm (l z) (h : T l z) : stateType M z root (body root l) := by
        by_cases eq : l = k
        · subst l
          exact operand ▸ (show stateType M z root u from ⟨hu, (show Y z by simpa [T] using h).1⟩)
        · simpa [T, eq] using h
      have hc := stateType_nextCompatible M t root
      have pos (l) (req : stateType M t root (.next (owner root l) (body root l))) :
          M.cpre (members (owner root l)) (T l) t := by
        by_cases eq : l = k
        · subst l
          simpa [T, own] using force
        · simpa [T, eq] using hc.positive _ _ req
      obtain ⟨move, yes, no⟩ := matching_targets M.toGame t (owner root)
        _ (fun l => stateType M t root (.neg (.next (owner root l) (body root l))))
        T (fun l z => ¬ stateType M z root (body root l)) pos (fun l => hc.negative _ _) v
      obtain ⟨j, child⟩ := cover (M.next t move)
      have progress : Y (M.next t move) := by
        have h := yes k (by simpa [own, operand] using nxt) (by simpa [own] using voted)
        simpa [T] using h
      refine ⟨j, ⟨fun l req votes => (child _).mpr (norm l _ (yes l ((parent _).mp req) votes)), ?_⟩,
        (layer_correct ..).mp (progress.2 j child)⟩
      intro l req votes
      exact (child _).mpr ((opposite_label (stateType_isType M _ root) (slot_body_mem root l)).mpr
        (no l ((parent _).mp req) votes))
    exact ⟨rows.length + 1, .branch uc pendingHere nonempty
      (fun v hv => (kids v hv).choose) (fun v hv => (kids v hv).choose_spec.1)
      (fun v hv => (kids v hv).choose_spec.2)⟩

private theorem escape_direction (root : InputFormula n p) (c : Vector Bool n) (a : InputFormula n p)
    (v : RootProfile root) :
    v ∈ directions root (.escape c a) ↔ ∃ i : Fin (slots root).length,
      (slots root)[i.val] = (c, .always c a) ∧ negativeMatch (owner root) v i := by
  simp [mem_directions, triggers, List.any_eq_true, List.mem_finRange, owner]

private theorem unsafe_induction (G : Game (Fin n) State) (C : Fin n → Prop) (P Y : State → Prop)
    (closed : ∀ t, (¬ P t) ∨ (¬ G.cpre C (fun z => ¬ Y z) t) → Y t)
    (s : State) (unsafeAt : ¬ G.safe C P s) : Y s := by
  classical
  apply Classical.byContradiction
  intro bad
  apply unsafeAt
  apply G.safe_of_invariant C P (fun z => ¬ Y z) _ s bad
  intro t outside
  exact ⟨Classical.byContradiction (fun h => outside (closed t (Or.inl h))),
    Classical.byContradiction (fun h => outside (closed t (Or.inr h)))⟩

/-- Dual progress for a genuine negative always request. Each coalition move
admits a reply, and other requests at the signed profile still match. -/
theorem escape_hasWitness (M : Model (Fin n) State (Fin p)) (root : InputFormula n p)
    (c : Vector Bool n) (a : InputFormula n p) (rows : List (List (InputFormula n p)))
    (cover : ∀ t, ∃ i : Fin rows.length, Represents M t root rows[i.val])
    (s : State) (i : Fin rows.length) (rep : Represents M s root rows[i.val])
    (mem : InputFormula.neg (.always c a) ∈ rows[i.val]) :
    hasWitness root (.escape c a) rows i = true := by
  classical
  let g := InputFormula.always c a
  let e := Eventuality.escape c a
  obtain ⟨hu, truth⟩ := (rep _).mp mem
  have ig : g ∈ closure root := closure_closed root _ hu _ (by simp [g, obligations])
  have ia : a ∈ closure root := closure_closed root _ ig _ (by simp [g, obligations])
  have ix : .next c g ∈ closure root := closure_closed root _ ig _ (by simp [g, obligations])
  have inNeg : .neg (.next c g) ∈ closure root := closure_closed root _ ix _ (by simp [obligations])
  let Y (t : State) := (¬ M.Satisfies g.decode t) ∧
    ∀ j : Fin rows.length, Represents M t root rows[j.val] → hasWitness root e rows j = true
  suffices done : Y s from done.2 i rep
  apply unsafe_induction M.toGame (members c) (M.Satisfies a.decode) Y _ s truth
  intro t step
  have fail : ¬ M.Satisfies g.decode t := by
    intro safe
    obtain ⟨now, keep⟩ := M.safe_postfixed (C := members c) (P := M.Satisfies a.decode) safe
    exact step.elim (fun h => h now) (fun h => h (M.cpre_mono _ (fun _ hx bad => bad.1 hx) keep))
  refine ⟨fail, ?_⟩
  intro r parent
  have ec : e.claim ∈ rows[r.val] := (parent _).mpr ⟨hu, fail⟩
  apply (hasWitness_iff ..).mpr
  rcases step with hit | block
  · have done := (opposite_label (stateType_isType M t root) ia).mpr (fun h => hit h.2)
    exact ⟨1, .leaf ec ((parent _).mpr done)⟩
  · have nxt : stateType M t root (.neg (.next c g)) := by
      refine ⟨inNeg, fun safe => block (M.cpre_mono _ (fun _ hx bad => bad.1 hx)
        ((M.satisfies_next_iff_cpre (members c) g.decode t).mp safe))⟩
    have replies (move : M.CoalitionMove (members c) t) :
        ∃ j, M.Compatible (members c) t move j ∧ Y (M.next t j) := by
      apply Classical.byContradiction
      intro none
      exact block ⟨move, fun j compat hy => none ⟨j, compat, hy⟩⟩
    obtain ⟨idx, bound, atIx⟩ := List.getElem_of_mem ((mem_slots root c g).mpr ix)
    let k : Fin (slots root).length := ⟨idx,bound⟩
    have nonempty : (directions root e).isEmpty = false := by
      have ex : ∃ v, negativeMatch (owner root) v k := by
        by_cases grand : ∀ x : Fin n, (owner root k)[x.val] = true
        · exact ⟨fun _ => .inl k, Or.inl grand⟩
        · obtain ⟨x, outside⟩ := Classical.not_forall.mp grand
          exact ⟨_, Or.inr (refutation_complete (owner root) k (fun _ => k) (by simpa using outside))⟩
      obtain ⟨v,hv⟩ := ex
      have hd := (escape_direction root c a v).mpr ⟨k,atIx,hv⟩
      cases h : directions root e <;> simp_all [e]
    have kids (v : RootProfile root) (hv : v ∈ directions root e) :
        ∃ j : Fin rows.length, Matches root rows[r.val] rows[j.val] v ∧ Witness root e rows rows.length j := by
      obtain ⟨l, slot, voted⟩ := (escape_direction ..).mp hv
      have own : owner root l = c := congrArg Prod.fst slot
      have operand : body root l = g := congrArg Prod.snd slot
      let U (d : Fin (slots root).length) (z : State) :=
        if d = l then Y z else ¬ stateType M z root (body root d)
      have norm (d z) (h : U d z) : ¬ stateType M z root (body root d) := by
        by_cases eq : d = l
        · subst d
          intro hstate
          exact (show Y z by simpa [U] using h).1 (by simpa [operand] using hstate.2)
        · simpa [U, eq] using h
      have hc := stateType_nextCompatible M t root
      have neg (d) (req : stateType M t root (.neg (.next (owner root d) (body root d)))) :
          ∀ move : M.CoalitionMove (members (owner root d)) t,
          ∃ j, M.Compatible (members (owner root d)) t move j ∧ U d (M.next t j) := by
        by_cases eq : d = l
        · subst d
          have replyOwner : ∀ move : M.CoalitionMove (members (owner root l)) t,
              ∃ j, M.Compatible (members (owner root l)) t move j ∧ Y (M.next t j) :=
            own.symm ▸ replies
          simpa only [U, if_pos rfl] using replyOwner
        · simpa [U, eq] using hc.negative _ _ req
      obtain ⟨move, yes, no⟩ := matching_targets M.toGame t (owner root)
        (fun d => stateType M t root (.next (owner root d) (body root d))) _
        (fun d z => stateType M z root (body root d)) U (fun d => hc.positive _ _) neg v
      obtain ⟨j, child⟩ := cover (M.next t move)
      have progress : Y (M.next t move) := by
        have h := no l (by simpa [own, operand] using nxt) voted
        simpa [U] using h
      refine ⟨j, ⟨fun d req votes => (child _).mpr (yes d ((parent _).mp req) votes), ?_⟩,
        (layer_correct ..).mp (progress.2 j child)⟩
      intro d req votes
      exact (child _).mpr ((opposite_label (stateType_isType M _ root) (slot_body_mem root d)).mpr
        (norm d _ (no d ((parent _).mp req) votes)))
    exact ⟨rows.length + 1, .branch ec (decide_eq_true ((parent _).mpr nxt)) nonempty
      (fun v hv => (kids v hv).choose) (fun v hv => (kids v hv).choose_spec.1)
      (fun v hv => (kids v hv).choose_spec.2)⟩

end ATL.TypeElimination.Voting.Eventuality
