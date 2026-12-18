import ATL.Satisfiability.BranchingWitness
import ATL.Encoding.SignatureWords

/-! Exact lengths under the repository's dense masks, three-bit tags,
fixed-width atom indices and two unary signature headers. -/
namespace ATL.Branching
open Encoding
variable {k : Nat}

theorem chain_nodes (a : Fin k) (xs : List (Fin k)) :
    (chain a xs).decode.nodeCount + 4 = 13 * (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [chain, choice, both, InputFormula.decode, Formula.nodeCount, List.length_cons]
    omega

theorem chain_masks (a : Fin k) (xs : List (Fin k)) :
    (chain a xs).maskCount = 2 * (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [chain, choice, both, InputFormula.maskCount, List.length_cons]
    omega

theorem chain_payload (a : Fin k) (xs : List (Fin k)) (w : Nat) :
    (chain a xs).payloadBits w + 12 = (xs.length + 1) * (39 + 2*k + 2*w) := by
  induction xs with
  | nil => simp [chain, choice, both, InputFormula.payloadBits]; omega
  | cons i xs ih =>
    simp only [chain, choice, both, InputFormula.payloadBits, List.length_cons]
    rw [Nat.succ_mul]
    omega

private theorem rest_length (a : Fin k) : ((List.finRange k).erase a).length + 1 = k := by
  rw [List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]
  have := a.isLt
  omega

theorem nodes (pos : 0 < k) : (tree pos).decode.nodeCount = 13*k - 4 := by
  let a : Fin k := ⟨0, pos⟩
  have h := chain_nodes a ((List.finRange k).erase a)
  rw [rest_length] at h
  unfold tree
  exact Nat.eq_sub_of_add_eq h

theorem masks (pos : 0 < k) : (tree pos).maskCount = 2*k := by
  unfold tree
  dsimp only
  rw [chain_masks, rest_length]

theorem mask_bits (pos : 0 < k) : (tree pos).maskCount * k = 2*k^2 := by
  rw [masks, Nat.pow_two, Nat.mul_assoc]

theorem payload (pos : 0 < k) (w : Nat) :
    (tree pos).payloadBits w = 3 * (tree pos).decode.nodeCount + 2*k^2 + 2*k*w := by
  rw [nodes]
  unfold tree
  dsimp only
  have h := chain_payload (⟨0, pos⟩ : Fin k) ((List.finRange k).erase ⟨0, pos⟩) w
  rw [rest_length, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 39,
      ← Nat.mul_assoc, Nat.mul_comm k 2, ← Nat.mul_assoc, Nat.mul_comm k 2] at h
  rw [Nat.pow_two, ← Nat.mul_assoc]
  omega

def input (pos : 0 < k) : FormulaInput := ⟨k, k, tree pos⟩

theorem encoded_length (pos : 0 < k) :
    (encodeFormula (input pos)).length =
      2*(k+1) + 3*(13*k-4) + 2*k^2 + 2*k*indexWidth k := by
  rw [encodeFormula_length]
  simp only [input, payload, nodes]
  omega

theorem support_chain (first a : Fin k) (xs : List (Fin k)) :
    (chain first xs).decode.support a ↔ a = first ∨ a ∈ xs := by
  induction xs with
  | nil => simp [chain, choice, both, InputFormula.decode, Formula.support, members_singleton]
  | cons i xs ih =>
    simp only [chain, choice, both, InputFormula.decode, Formula.support, members_singleton,
      ih, List.mem_cons]
    grind

theorem all_named (pos : 0 < k) (a : Fin k) : (tree pos).decode.support a := by
  unfold tree
  dsimp only
  rw [support_chain]
  by_cases eq : a = (⟨0, pos⟩ : Fin k)
  · exact .inl eq
  · exact .inr ((List.mem_erase_of_ne eq).mpr (List.mem_finRange a))

/-- The witness uses the original signature even for the tight language. -/
theorem accepted (pos : 0 < k) :
    let w := encodeFormula (input pos)
    fixedSAT k w = true ∧ suppliedSAT w = true ∧ tightSAT w = true ∧ generalSAT w = true := by
  have sat := satisfiable pos
  have renamed : FiniteSatisfiable ((tree pos).decode.renamePlayers id) := by simpa using sat
  have faithful : (tree pos).decode.Faithful id := fun _ _ _ _ eq => eq
  have exactNames : ¬ (tree pos).decode.HasOutsider id := by
    rintro ⟨a, miss⟩
    exact miss a (all_named pos a) rfl
  exact ⟨(fixedSAT_iff ..).mpr ⟨input pos, rfl, rfl, sat⟩,
    (suppliedSAT_iff ..).mpr ⟨input pos, rfl, sat⟩,
    (tightSAT_iff ..).mpr ⟨input pos, rfl, k, id, faithful, exactNames, renamed⟩,
    (generalSAT_iff ..).mpr ⟨input pos, rfl, k, id, faithful, renamed⟩⟩

end ATL.Branching
