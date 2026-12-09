import ATL.Game.Basic

/-! The finite move table of Goranko and van Drimmelen, Lemma 33.
The first m digits name positive requests. Starting at m, the residues of
the next l digits collectively select a negative request modulo l. -/
namespace ATL.MoveTable

/-- Total arena used at the root of a simple tree. Each complete profile at
the root reaches a distinct child. Only the root transitions enter Lemma 33. -/
def game (n k : Nat) (positive : 0 < k) : Game (Fin n) (Option (Fin n → Fin k)) where
  Action _ _ := Fin k
  actionNonempty _ _ := ⟨⟨0, positive⟩⟩
  next _ j := some j

/-- Base-k index of a child, with the first agent as the least significant digit. -/
def childIndex {k : Nat} : {n : Nat} → (Fin n → Fin k) → Fin (k ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, j =>
    let tail := childIndex (fun a : Fin n => j a.succ)
    ⟨(j 0).val + k * tail.val, by
      have step := Nat.add_lt_add_right (j 0).isLt (k * tail.val)
      have bound := Nat.mul_le_mul_left k tail.isLt
      rw [Nat.pow_succ, Nat.mul_comm (k ^ n)]
      calc
        _ < k * (tail.val + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := bound⟩

/-- Recover all moves from the index of a child. -/
def profileOfIndex {k : Nat} (hk : 0 < k) : {n : Nat} → Fin (k ^ n) → Fin n → Fin k
  | 0, _ => Fin.elim0
  | n + 1, i => Fin.cases ⟨i.val % k, Nat.mod_lt _ hk⟩
      (profileOfIndex hk (n := n) ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr
        (by simpa [Nat.pow_succ] using i.isLt)⟩)

theorem index_profile {k : Nat} (hk : 0 < k) {n : Nat} (i : Fin (k ^ n)) :
    childIndex (profileOfIndex hk i) = i := by
  induction n with
  | zero => apply Fin.ext; have := i.isLt; simp_all [childIndex]
  | succ n ih =>
    apply Fin.ext
    simp [childIndex, profileOfIndex, ih, Nat.mod_add_div]

theorem profile_index {k : Nat} (hk : 0 < k) {n : Nat} (j : Fin n → Fin k) :
    profileOfIndex hk (childIndex j) = j := by
  induction n with
  | zero => funext a; exact Fin.elim0 a
  | succ n ih =>
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · apply Fin.ext
      simp [profileOfIndex, childIndex, Nat.mod_eq_of_lt (j 0).isLt]
    · simp [profileOfIndex, childIndex, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (j 0).isLt, ih]

private def contribution (m l digit : Nat) := if digit < m + l then digit - m else 0

/-- Only digits in the block [m, m + l) contribute to the negative index. -/
def vote {n k : Nat} (m l : Nat) (j : Fin n → Fin k) :=
  ((List.finRange n).map fun a => contribution m l (j a).val).sum

private theorem residue (s i l : Nat) (hi : i < l) :
    ∃ r, r < l ∧ (r + s) % l = i := by
  let t := s % l
  have ht : t < l := Nat.mod_lt _ (by omega)
  by_cases h : t ≤ i
  · refine ⟨i - t, by omega, ?_⟩
    rw [← Nat.add_mod_mod]
    change (i - t + t) % l = i
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hi]
  · refine ⟨l + i - t, by omega, ?_⟩
    rw [← Nat.add_mod_mod]
    change (l + i - t + t) % l = i
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hi]

/-- Every partial move of a proper coalition admits a completion that selects
any prescribed negative index and makes all outside agents use negative digits. -/
theorem reply {n k m l : Nat} (room : m + l ≤ k) (B : Fin n → Prop)
    (outside : ∃ a, ¬ B a) (i : Fin l) (move : (a : Fin n) → B a → Fin k) :
    ∃ j : Fin n → Fin k, (∀ a (h : B a), j a = move a h) ∧
      (∀ a, ¬ B a → m ≤ (j a).val ∧ (j a).val < m + l) ∧ vote m l j % l = i.val := by
  classical
  obtain ⟨a, ha⟩ := outside
  let rest := (List.finRange n).erase a
  let baseline (b : Fin n) : Fin k := if h : B b then move b h else ⟨m, by have := i.isLt; omega⟩
  let sum := (rest.map fun b => contribution m l (baseline b).val).sum
  obtain ⟨r, hr, hit⟩ := residue sum i.val l i.isLt
  let j (b : Fin n) : Fin k := if b = a then ⟨m + r, by omega⟩ else baseline b
  refine ⟨j, ?_, ?_, ?_⟩
  · intro b hb
    have ne : b ≠ a := fun e => ha (e ▸ hb)
    simp [j, baseline, ne, hb]
  · intro b hb
    have := i.isLt
    by_cases h : b = a <;> simp [j, baseline, h, hb] <;> omega
  · have perm := (List.perm_cons_erase (List.mem_finRange a)).map (fun b => contribution m l (j b).val)
    have unchanged : rest.map (fun b => contribution m l (j b).val) = rest.map (fun b => contribution m l (baseline b).val) := by
      apply List.map_inj_left.mpr
      intro b hb
      have ne : b ≠ a := fun e => (List.nodup_finRange n).not_mem_erase (e ▸ hb)
      simp [j, ne]
    unfold vote
    rw [perm.sum_nat]
    change (contribution m l (j a).val + (rest.map _).sum) % l = _
    rw [unchanged]
    simpa [j, sum, contribution, hr] using hit

end ATL.MoveTable
