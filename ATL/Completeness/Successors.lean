import ATL.Completeness.LocalLabels
import ATL.Completeness.MoveTable

/-! Selection and consistency of the child labels in Lemma 33. Positive
requests are indexed by their position, even when two targets coincide. -/
namespace ATL.OneStep
open NormalForm
variable {n k : Nat} {Atom : Type}

abbrev Request (n : Nat) (Atom : Type) := (Fin n → Prop) × NormalForm (Fin n) Atom

private def supported (pos : List (Request n Atom)) (j : Fin n → Fin k) (i : Fin pos.length) :=
  ∀ a, pos[i].1 a → (j a).val = i.val

private noncomputable def indices (pos : List (Request n Atom)) (j : Fin n → Fin k) := by
  classical exact (List.finRange pos.length).filter fun i => decide (supported pos j i)

private theorem mem_indices (pos : List (Request n Atom)) (j : Fin n → Fin k) (i) :
    i ∈ indices pos j ↔ supported pos j i := by
  classical simp [indices, List.mem_finRange]

private noncomputable def chosen (pos : List (Request n Atom)) (j : Fin n → Fin k) :=
  (indices pos j).map fun i => pos[i]

private theorem chosen_apart (pos : List (Request n Atom)) (j : Fin n → Fin k) :
    (chosen pos j).Pairwise fun c d => ∀ a, c.1 a → d.1 a → False := by
  classical
  apply List.pairwise_map.mpr
  have unique : (indices pos j).Nodup := (List.nodup_finRange _).filter _
  apply unique.imp_of_mem
  intro i t hi ht ne a ha hb
  exact ne (Fin.ext (((mem_indices ..).mp hi a ha).symm.trans ((mem_indices ..).mp ht a hb)))

private noncomputable def hit (m : Nat) (neg : List (Request n Atom)) (j : Fin n → Fin k) :
    Option (Request n Atom) := by
  classical
  exact if h : 0 < neg.length then
    let c := neg[MoveTable.vote m neg.length j % neg.length]'(Nat.mod_lt _ h)
    if ∀ a, ¬ c.1 a → m ≤ (j a).val ∧ (j a).val < m + neg.length then some c else none
  else none

private theorem hit_spec {m : Nat} {neg : List (Request n Atom)} {j : Fin n → Fin k} {c}
    (h : hit m neg j = some c) : c ∈ neg ∧ ∀ a, ¬ c.1 a → m ≤ (j a).val ∧ (j a).val < m + neg.length := by
  classical
  unfold hit at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨List.getElem_mem .., by assumption⟩
    · contradiction
  · contradiction

/-- Label at the child indexed by a complete move profile. -/
noncomputable def child (pos neg : List (Request n Atom)) (j : Fin n → Fin k) :=
  (chosen pos j).map Prod.snd ++ ((hit pos.length neg j).toList.map (fun c => c.2.dual))

theorem positive_child (pos neg : List (Request n Atom)) (room : pos.length + neg.length ≤ k)
    {A φ} (h : (A, φ) ∈ pos) :
    ∃ move : (a : Fin n) → A a → Fin k, ∀ j, (∀ a ha, j a = move a ha) → φ ∈ child pos neg j := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  let idx : Fin pos.length := ⟨i, hi⟩
  refine ⟨fun _ _ => ⟨i, by omega⟩, fun j hj => List.mem_append_left _ ?_⟩
  have supp : supported pos j idx := by
    intro a ha
    rw [show pos[idx] = (A, φ) from e] at ha
    exact congrArg Fin.val (hj a ha)
  exact List.mem_map.mpr ⟨(A, φ), List.mem_map.mpr ⟨idx, (mem_indices ..).mpr supp, e⟩, rfl⟩

theorem negative_child (pos neg : List (Request n Atom)) (room : pos.length + neg.length ≤ k)
    {B φ} (h : (B, φ) ∈ neg) (out : ∃ a, ¬ B a) (move : (a : Fin n) → B a → Fin k) :
    ∃ j, (∀ a ha, j a = move a ha) ∧ φ.dual ∈ child pos neg j := by
  classical
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, hb, hv⟩ := MoveTable.reply room B out ⟨i, hi⟩ move
  have key : neg[MoveTable.vote pos.length neg.length j % neg.length]'(by omega) = (B, φ) := by
    simpa only [hv] using e
  have hh : hit pos.length neg j = some (B, φ) := by
    simp [hit, show 0 < neg.length by omega, key]
    exact hb
  exact ⟨j, hj, List.mem_append_right _ (by simp [hh])⟩

theorem child_consistent (p : Atom) {R : Formula (Fin n) Atom} (hR : Consistent p R)
    (pos neg : List (Request n Atom))
    (hpos : ∀ c ∈ pos, Derivable p (.imp R (.next c.1 c.2.toFormula)))
    (hneg : ∀ c ∈ neg, Derivable p (.imp R (.neg (.next c.1 c.2.toFormula))))
    (j : Fin n → Fin k) : Consistent p (labelFormula p (child pos neg j)) := by
  classical
  let encode (c : Request n Atom) := (c.1, c.2.toFormula)
  let cs := (chosen pos j).map encode
  have apart : cs.Pairwise fun c d => ∀ a, c.1 a → d.1 a → False :=
    List.pairwise_map.mpr (chosen_apart pos j)
  have positive : ∀ c ∈ cs, Derivable p (.imp R (.next c.1 c.2)) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact hpos _ (List.getElem_mem ..)
  have body : cs.map Prod.snd = ((chosen pos j).map Prod.snd).map toFormula := by simp [cs, encode]
  cases hh : hit pos.length neg j with
  | none =>
    have bottom : Derivable p (.imp R (.neg (.next (fun _ => True) (.falsity p)))) :=
      Derivable.of_prop_consequence p (.bottom _) (fun _ h => Or.inr h)
    have hc := Derivable.consistent_successor hR positive bottom apart (fun _ _ _ _ => trivial)
    apply Derivable.consistent_of_imp hc
    apply Derivable.taut
    intro v
    simp only [child, hh, Option.toList_none, List.map_nil, List.append_nil, labelFormula,
      body, Formula.imp, Formula.conj, Formula.propEval]
    grind
  | some d =>
    have spec := hit_spec hh
    have inside : ∀ c ∈ cs, ∀ a, c.1 a → d.1 a := by
      intro c hc a ha
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      apply Classical.byContradiction
      intro outside
      have atLeast := (spec.2 a outside).1
      have digit := (mem_indices ..).mp hi a ha
      have := i.isLt
      omega
    have hc := Derivable.consistent_successor hR positive (hneg _ spec.1) apart inside
    apply Derivable.consistent_of_imp hc
    apply Derivable.taut
    intro v
    simp only [child, hh, labelFormula, body, Formula.imp, Formula.conj, Formula.propEval,
      Formula.propEval_conjunction, List.map_append, Option.toList_some, List.map_cons,
      List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind [propEval_dual]

end ATL.OneStep
