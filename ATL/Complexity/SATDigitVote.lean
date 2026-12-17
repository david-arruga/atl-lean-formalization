import ATL.Complexity.SATDigitZero

/-! Local physical tests for the sign and both signed targets. No
cooperation assumption on the owners is needed here. -/
namespace ATL.Complexity.SATDigitVote
open SATDigitLayout SATDigitQuery SATDigitAddress SATProfileGuard

def low := query false [true]
def positive := query true [false]
def negative : Test := ⟨_,BooleanLink.machine (· || ·) (query true [true,false]).2
  (BooleanLink.machine (· && ·) (query true [true,true]).2 SATDigitZero.machine.2)⟩

def budget (a m j : Nat) :=
  cost (m+m) a m j [true,false] + (cost (m+m) a m j [true,true]+4)

theorem low_spec (m d : Nat) : decide (d < m) = (localVote m d).isLeft := by
  unfold localVote; split <;> rename_i h
  · rw [decide_eq_true h]; rfl
  · rw [decide_eq_false h]; split <;> rfl

theorem pos_spec (m j d : Nat) (lt : j < m) :
    decide (d = j) = decide (localVote m d = .inl j) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  unfold localVote; split <;> first | simp | split <;> simp
  all_goals omega

theorem neg_spec (m j d : Nat) (lt : j < m) (le : d ≤ m+m) :
    (decide (d = m+j) || (decide (d = m+m) && decide (j = 0))) =
      decide (localVote m d = .inr j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold localVote
  split
  · simp; omega
  · split <;> simp <;> omega

variable (ds : List Nat) (a m j d : Nat) (ok : ∀ u ∈ ds, u ≤ m+m)
  (hit : ds[a]? = some d)
local notation "s" => board ds (m+m) a m j []
include ok hit

theorem sign_call :
    Runs low s (localVote m d).isLeft (cost (m+m) a m j [true]) := by
  rw [← low_spec]
  have h := SATDigitQuery.call ds (m+m) a m j d ok hit false [true] (by simp [offset])
  simpa only [low,offset,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,
    Nat.add_zero,SATDigitCompare.result,Bool.false_eq_true,if_false] using h

theorem positive_call (lt : j < m) :
    Runs positive s (decide (localVote m d = .inl j)) (cost (m+m) a m j [false]) := by
  rw [← pos_spec _ _ _ lt]
  have h := SATDigitQuery.call ds (m+m) a m j d ok hit true [false] (by simp [offset]; omega)
  simpa only [positive,offset,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,
    Nat.add_zero,SATDigitCompare.result,Bool.false_eq_true,if_false] using h

theorem negative_call (lt : j < m) :
    Runs negative s (decide (localVote m d = .inr j)) (budget a m j) := by
  rw [← neg_spec _ _ _ lt (ok d (List.mem_of_getElem? hit))]
  obtain ⟨_,ht,p⟩ := SATDigitQuery.call ds (m+m) a m j d ok hit true
    [true,false] (by simp [offset]; omega)
  obtain ⟨_,hu,q⟩ := SATDigitQuery.call ds (m+m) a m j d ok hit true [true,true] (by simp [offset])
  obtain ⟨_,hv,r⟩ := SATDigitZero.call ds (m+m) a m j
  simp only [offset,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,
    Nat.add_zero,SATDigitCompare.result,Bool.false_eq_true,if_false] at p q
  exact ⟨_,Nat.add_le_add ht (Nat.add_le_add hu hv),
    BooleanLink.call (· || ·) p (BooleanLink.call (· && ·) q r)⟩

end ATL.Complexity.SATDigitVote
