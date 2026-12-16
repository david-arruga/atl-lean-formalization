import ATL.Complexity.ProfileInverse

/-! Masked mixed radices. A nonmember has one possible projected
digit, so that no enumeration of coalitions or proposals is needed. -/
namespace ATL.Complexity.ProposalRank
open Encoding ProfileInverse
variable {k : Nat} (d : Menus k) (a : Fin k → Bool)

def radix (i : Fin k) : Block.Positive := if a i then d i else ⟨1,by decide⟩
def count := entries (radix d a)

def project (j : Joint d) : Joint (radix d a) := fun i =>
  ⟨if a i then (j i).val else 0,by
    cases e : a i <;> simp [radix,e]⟩

def rank (j : Joint d) := code (radix d a) (project d a j)

theorem agree (j l : Joint d) :
    rank d a j = rank d a l ↔ ∀ i, a i = true → j i = l i := by
  constructor
  · intro h i m
    have e := congrArg (unrank (radix d a)) h
    unfold rank at e
    rw [digits,digits] at e
    apply Fin.ext
    simpa [project,m] using congrArg Fin.val (congrFun e i)
  · intro h
    apply congrArg (code (radix d a))
    funext i
    apply Fin.ext
    cases m : a i with
    | false => simp [project,m]
    | true => simp [project,m,h i m]

theorem empty (j : Joint d) : (rank d (fun _ => false) j).val = 0 := by
  change ProfileRank.rank _ _ = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ProfileRank.rank]
    change 0 * _ + ProfileRank.rank _ (project (tailMenus d) (fun _ => false)
      (ProfileRank.rest j)) = _
    rw [ih,Nat.zero_mul,Nat.zero_add]

theorem full (j : Joint d) : (rank d (fun _ => true) j).val = ProfileRank.rank d j := rfl

theorem product :
    count d a * count d (fun i => !a i) = entries d := by
  unfold count
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries,entries,entries,Nat.mul_mul_mul_comm]
    have h := ih (tailMenus d) (fun i => a i.succ)
    change entries (tailMenus (radix d a)) * entries (tailMenus (radix d (fun i => !a i))) = _ at h
    rw [h]
    cases e : a 0 <;> simp [radix,e]

theorem bounded : count d a ≤ entries d := by
  rw [← product d a]
  exact Nat.le_mul_of_pos_right _ (entries_pos _)

end ATL.Complexity.ProposalRank
