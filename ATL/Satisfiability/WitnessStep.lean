import ATL.Satisfiability.Elimination

/-! Complete a single witness node to a full table of legal CGS transitions.
Each profile either continues the active witness at smaller height or can
use any matching successor. -/
namespace ATL.TypeElimination.Voting.Eventuality
variable {n p : Nat}
variable (root : InputFormula n p) (e : Eventuality n p) (rows : List (List (InputFormula n p)))

private def advances (i : Fin rows.length) (v : RootProfile root) (h : Nat) : Bool :=
  layer root e rows (h+1) i && decide (e.goal ∉ rows[i.val]) && triggers root e v

private def eligible (i : Fin rows.length) (v : RootProfile root) (h : Nat) (k : Fin rows.length) : Bool :=
  decide (Matches root rows[i.val] rows[k.val] v) &&
    (!advances root e rows i v h || layer root e rows h k)

/-- Select a surviving index for a joint move with h layers left at the child.
With no applicable progress requirement it selects any matching child.
The parent index is the default when no next slots exist or the search fails. -/
def witnessStep (i : Fin rows.length) (h : Nat) (j : RootDigits root) : Fin rows.length :=
  if hm : 0 < (slots root).length then
    ((List.finRange rows.length).find? (eligible root e rows i (signedVotes (ownerOf root) hm j) h)).getD i
  else i

private theorem matching_index (i : Fin rows.length) (live : survivesNext root rows[i.val] rows = true)
    (hm : 0 < (slots root).length) (j : RootDigits root) :
    ∃ k : Fin rows.length, Matches root rows[i.val] rows[k.val] (signedVotes (ownerOf root) hm j) := by
  have yes := (survivesNext_iff ..).mp live j
  cases eq : selectChild root rows[i.val] rows j with
  | none => simp [eq] at yes
  | some row =>
    have found := chooseSuccessor_sound (by simpa [selectChild, hm] using eq :
      chooseSuccessor root rows[i.val] (signedVotes (ownerOf root) hm j) rows = some row)
    obtain ⟨k, hk, same⟩ := List.getElem_of_mem found.1
    exact ⟨⟨k,hk⟩, same.symm ▸ found.2⟩

private theorem step_eligible (i : Fin rows.length) (h : Nat) (live : survivesNext root rows[i.val] rows = true)
    (hm : 0 < (slots root).length) (j : RootDigits root) :
    eligible root e rows i (signedVotes (ownerOf root) hm j) h (witnessStep root e rows i h j) = true := by
  let v := signedVotes (ownerOf root) hm j
  have someChild : ∃ k, eligible root e rows i v h k = true := by
    by_cases active : advances root e rows i v h = true
    · obtain ⟨⟨atLayer, missing⟩, fired⟩ := (show (layer root e rows (h+1) i = true ∧ e.goal ∉ rows[i.val]) ∧ triggers root e v = true by
        simpa [advances] using active)
      have dir := (mem_directions ..).mpr fired
      cases (layer_correct ..).mp atLayer with
      | leaf _ goal => exact (missing goal).elim
      | branch _ _ _ child matchChild lower =>
        exact ⟨child v dir, by simp [eligible, active, matchChild v dir,
          (layer_correct ..).mpr (lower v dir)]⟩
    · obtain ⟨k, mk⟩ := matching_index root rows i live hm j
      have off : advances root e rows i v h = false := by cases b : advances root e rows i v h <;> simp_all
      exact ⟨k, by simp [eligible, off, v, mk]⟩
  obtain ⟨k, hk⟩ := someChild
  cases found : (List.finRange rows.length).find? (eligible root e rows i v h) with
  | none => exact ((List.find?_eq_none.mp found k (List.mem_finRange k)) hk).elim
  | some idx =>
    have ok := List.find?_some found
    unfold witnessStep
    rw [dif_pos hm]
    change eligible root e rows i v h (((List.finRange rows.length).find? (eligible root e rows i v h)).getD i) = true
    rw [found]
    exact ok

/-- All legal moves meet the signed next clauses. On every required profile
of an unfulfilled request the very same child has a witness one layer lower. -/
theorem witnessStep_spec (i : Fin rows.length) (h : Nat)
    (typed : ∀ k : Fin rows.length, IsType root (· ∈ rows[k.val]))
    (live : survivesNext root rows[i.val] rows = true) :
    let child := witnessStep root e rows i h
    NextCompatible (arena root) none (· ∈ rows[i.val])
      (fun s a => a ∈ s.elim rows[i.val] (fun j => rows[(child j).val])) ∧
    (Witness root e rows (h+1) i → ∀ (hm : 0 < (slots root).length) (j : RootDigits root), e.goal ∉ rows[i.val] →
      signedVotes (ownerOf root) hm j ∈ directions root e → Witness root e rows h (child j)) := by
  dsimp only
  constructor
  · apply matching_nextCompatible root rows[i.val] _ (typed i) (fun j => typed _)
    intro hm j
    have ok := step_eligible root e rows i h live hm j
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  · intro w hm j missing dir
    have both := step_eligible root e rows i h live hm j
    simp only [eligible, Bool.and_eq_true] at both
    have ok := both.2
    exact (layer_correct ..).mp (by simpa [advances, (layer_correct ..).mpr w, missing, (mem_directions ..).mp dir] using ok)

/-- The selected table may need to skip a matching but non-progressing child. -/
example :
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    let e := Eventuality.reach #v[true] a b
    let u := e.claim
    let parent := [a, u, .next #v[true] u]
    let rows := [parent, [u, b]]
    let digit : RootDigits u := fun _ => ⟨0, by decide⟩
    selectChild u parent rows digit = some parent ∧
      witnessStep u e rows 0 1 digit = 1 := by decide

end ATL.TypeElimination.Voting.Eventuality
