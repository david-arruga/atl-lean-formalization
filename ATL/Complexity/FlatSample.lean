import ATL.Complexity.FlatMoment

/-! Sample a sorted list of critical times, retaining the root and its immediate successor. Extend the last instant constantly. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

def clip (N i : Nat) := min i (N-1)
def fixed (N : Nat) (t : Nat → Nat) := ∀ i, t (clip N i) = t i

theorem schedule (xs : List Nat) (l : xs.length+2 ≤ N) :
    ∃ t : Nat → Nat, ordered t ∧ fixed N t ∧ t 0 = 0 ∧ t 1 = 1 ∧ ∀ i ∈ xs, ∃ j, t j = i := by
  let ys := ((1 :: xs.map (max 1)).mergeSort (fun a b => decide (a ≤ b)))
  have d : ys.length = xs.length+1 := by simp [ys]
  have sorted : ys.Pairwise (· ≤ ·) := by
    have e := List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by intros; simp at *; omega) (by intros; simp; omega) (1 :: xs.map (max 1))
    simpa [ys] using e
  let t (i : Nat) := ys[min i xs.length]'(by omega)
  have mono (i j : Nat) (a : i ≤ j) : t i ≤ t j := by
    unfold t
    by_cases eq : min i xs.length = min j xs.length
    · simp [eq]
    exact List.pairwise_iff_getElem.mp sorted _ _ _ _ (by omega)
  have find (i : Nat) (a : i ∈ ys) : ∃ j, t j = i := by
    obtain ⟨j,h,e⟩ := List.getElem_of_mem a
    exact ⟨j,by simp [t,Nat.min_eq_left (show j ≤ xs.length by omega),e]⟩
  refine ⟨fun i => Nat.casesOn i 0 t,?_,?_,rfl,?_,?_⟩
  · rintro (_|i) (_|j) a <;> first | exact Nat.zero_le _ | exact mono i j (by omega) | omega
  · rintro (_|i)
    · rfl
    have e : clip N (i+1) = min i (N-2)+1 := by unfold clip; omega
    rw [e]
    change t (min i (N-2)) = t i
    unfold t
    simp [show min (min i (N-2)) xs.length = min i xs.length by omega]
  · change t 0 = 1
    obtain ⟨j,e⟩ := find 1 (by simp [ys])
    have := mono 0 j (Nat.zero_le _)
    have h : t 0 ∈ ys := List.getElem_mem _
    simp [ys] at h
    rcases h with h|⟨a,_,h⟩ <;> omega
  · intro i a
    by_cases b : i = 0
    · exact ⟨0,b.symm⟩
    obtain ⟨j,e⟩ := find i (by simp only [ys,List.mem_mergeSort,List.mem_cons,List.mem_map]; exact .inr ⟨i,a,by omega⟩)
    exact ⟨j+1,e⟩

end ATL.Complexity.FlatSAT.Temporal
