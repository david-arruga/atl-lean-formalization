import ATL.Satisfiability.ScheduledModel

/-! From the cyclic clock and descending witnesses to fulfillment of strategic
eventualities in the scheduled game. Labels are predicates on game states. -/
namespace ATL.TypeElimination.ScheduledModel
open Voting InputFormula
variable {n p : Nat}

abbrev labelled (root : InputFormula n p) (x : InputFormula n p) (s : State root) :=
  x ∈ (survivors root)[s.1.val]

theorem localType (root : InputFormula n p) (s : State root) : IsType root (fun x => labelled root x s) :=
  survivor_isType root (List.getElem_mem ..)

/-- An induction rule for waiting for a turn and then consuming its witness.
The turn rule only needs successors in directions required by the request. -/
theorem scheduled_induction (root : InputFormula n p) (e : Eventuality n p) (Y : State root → Prop)
    (goal : ∀ s, labelled root e.claim s → labelled root e.goal s → Y s)
    (waitStep : ∀ s, labelled root e.claim s → ¬ labelled root e.goal s →
      (∀ j, labelled root e.claim ((model root).next s j) → Y ((model root).next s j)) → Y s)
    (turnStep : ∀ s, labelled root e.claim s → ¬ labelled root e.goal s →
      (∀ (hm : 0 < (slots root).length) (j : RootDigits root),
        signedVotes (ownerOf root) hm j ∈ Eventuality.directions root e → Y ((model root).next s j)) → Y s)
    (s : State root) (claim : labelled root e.claim s) : Y s := by
  classical
  have block (h : Nat) (z : State root) (turn : active root z.2 = e)
      (budget : remaining root z.2 + 1 = h) (w : Eventuality.Witness root e (survivors root) h z.1) : Y z := by
    induction h generalizing z with
    | zero => cases w
    | succ k ih =>
      have mem : labelled root e.claim z := by cases w <;> assumption
      by_cases done : labelled root e.goal z
      · exact goal z mem done
      · apply turnStep z mem done
        intro hm j dir
        have lower := witness_progress root z (by simpa only [turn, budget] using w) hm j
          (by simpa only [turn] using done) (by simpa only [turn] using dir)
        rw [turn] at lower
        have rem : remaining root z.2 = k := by omega
        rw [rem] at lower
        cases k with
        | zero => cases lower
        | succ k =>
          obtain ⟨same, dec⟩ := inside_block root z.2 (by omega)
          exact ih ((model root).next z j) (same.trans turn) (dec.trans rem) lower
  have untilTurn (d : Nat) (z : State root) (mem : labelled root e.claim z)
      (turn : active root (advance root z.2 d) = e)
      (full : remaining root (advance root z.2 d) + 1 = width root) : Y z := by
    induction d generalizing z with
    | zero =>
      have eq : advance root z.2 0 = z.2 := Fin.ext (by simp [advance, Nat.mod_eq_of_lt z.2.isLt])
      rw [eq] at turn full
      have size : width root = (survivors root).length :=
        Nat.max_eq_right (Nat.zero_lt_of_lt z.1.isLt)
      exact block _ z turn (full.trans size)
        ((Eventuality.layer_correct ..).mp ((survivor_obligations root z.1).2 e mem))
    | succ d ih =>
      by_cases done : labelled root e.goal z
      · exact goal z mem done
      · apply waitStep z mem done
        intro j next
        have eq : advance root ((model root).next z j).2 d = advance root z.2 (d+1) := by
          simpa only [Nat.add_comm 1 d] using advance_add root z.2 1 d
        exact ih _ next (eq ▸ turn) (eq ▸ full)
  obtain ⟨d, _, turn, full⟩ := reaches_block root s.2 e ((localType root s).subset _ claim)
  exact untilTurn d s claim turn full

/-- Labelled until is precisely strong strategic until on the two labelled operands. -/
theorem labelled_until_iff (root : InputFormula n p) (c : Vector Bool n) (a b : InputFormula n p)
    (inside : InputFormula.until c a b ∈ closure root) (s : State root) :
    labelled root (.until c a b) s ↔
      (model root).reachUntil (members c) (labelled root a) (labelled root b) s := by
  let u := InputFormula.until c a b
  let M := model root
  let Y := M.reachUntil (members c) (labelled root a) (labelled root b)
  have nx : .next c u ∈ closure root := closure_closed root _ inside _ (by simp [u, obligations])
  have rule (z : State root) : labelled root u z ↔ labelled root b z ∨
      (labelled root a z ∧ labelled root (.next c u) z) := (localType root z).rules _ inside
  constructor
  · intro mem
    apply scheduled_induction root (.reach c a b) Y _ _ _ s mem
    · intro z _ hit
      exact (M.reachUntil_unfold ..).mpr (Or.inl hit)
    · intro z hu missing rest
      obtain ⟨guard, cont⟩ := (rule z).mp hu |>.resolve_left missing
      obtain ⟨move, win⟩ := (nextCompatible root z).positive c u cont
      exact (M.reachUntil_unfold ..).mpr (Or.inr ⟨guard, move, fun j hj => rest j (win j hj)⟩)
    · intro z hu missing rest
      obtain ⟨guard, _⟩ := (rule z).mp hu |>.resolve_left missing
      obtain ⟨ix, bound, atIx⟩ := List.getElem_of_mem ((mem_slots root c u).mpr nx)
      let k : Fin (slots root).length := ⟨ix, bound⟩
      have hm : 0 < (slots root).length := Nat.zero_lt_of_lt bound
      apply (M.reachUntil_unfold ..).mpr
      refine Or.inr ⟨guard, fun _ _ => ⟨ix, by change ix < (slots root).length + (slots root).length + 1; omega⟩, ?_⟩
      intro j compat
      apply rest hm j
      apply (Eventuality.reach_direction ..).mpr
      exact ⟨k, atIx, fun x hx => positive_digit _ hm j x k (congrArg Fin.val (compat x hx))⟩
  · apply M.reachUntil_induction (members c) (labelled root a) (labelled root b) (labelled root u)
    intro z step
    apply (rule z).mpr
    exact step.elim Or.inl (fun w => Or.inr ⟨w.1,
      (next_mem_iff (localType root z) (nextCompatible root z) c u nx).mpr w.2⟩)

end ATL.TypeElimination.ScheduledModel
