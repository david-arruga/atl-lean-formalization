import ATL.Complexity.RankPeak

/-! The stream agrees in order and multiplicity with the original
transition table. A forced coordinate can be skipped even if selected. -/
namespace ATL.Complexity.RankOrder
open Encoding ActiveMenus RankStream ProposalRank

variable (mask : Nat → Bool) {k : Nat}
def slice (b : Nat) (i : Fin k) := mask (b+i.val)
def value (d : Menus k) (b u : Nat) (j : Joint d) :=
  u * count d (slice mask b) + (rank d (slice mask b) j).val

theorem shift (b : Nat) :
    (fun i : Fin k => slice mask b i.succ) = slice mask (b+1) := by
  funext i
  simp [slice,Nat.add_assoc,Nat.add_comm 1]

theorem extend (d : Menus (k+1)) (b u : Nat) (i : Fin (d 0).val) (j : Joint (tailMenus d)) :
    value mask d b u (joinMove i j) =
      value mask (tailMenus d) (b+1) (child (mask b) (d 0).val u i) j := by
  unfold value count rank ProfileInverse.code
  simp only [entries,ProfileRank.rank]
  have f : ProfileRank.rest (project d (slice mask b) (joinMove i j)) =
      project (tailMenus d) (fun n => slice mask b n.succ) j := rfl
  rw [← shift]
  change u * (entries (tailMenus (radix d (slice mask b))) * (radix d (slice mask b) 0).val) +
    ((if slice mask b 0 then i.val else 0)*entries (tailMenus (radix d (slice mask b))) +
      ProfileRank.rank _ (ProfileRank.rest (project d (slice mask b) (joinMove i j)))) = _
  rw [f]
  have m : slice (k := k+1) mask b 0 = mask b := by simp [slice]
  rw [m]
  unfold child
  change u * (_ * (if slice mask b 0 then d 0 else (⟨1,by decide⟩ : Block.Positive)).val) + _ = _
  rw [m,Nat.mul_comm (entries _),← Nat.mul_assoc]
  cases mask b <;> simp only [if_true,reduceCtorEq,if_false,Nat.mul_one,Nat.zero_mul,
    Nat.zero_add,Nat.add_mul,Nat.add_assoc] <;> rfl

theorem forced {n : Nat} (h : n = 1) :
    List.finRange n = [⟨0,by omega⟩] := by
  subst n
  rfl

theorem order (d : Menus k) (b u : Nat) :
    ranks mask (directory d b) u = (fullProfiles d).map (value mask d b u) := by
  induction k generalizing b u with
  | zero =>
    simp [directory,ranks,fullProfiles,FiniteCGS.profiles,value,rank,
      ProfileInverse.code,count,entries,ProfileRank.rank]
  | succ k ih =>
    rw [directory,fullProfiles_succ,List.map_flatMap]
    split
    · rw [ranks]
      congr 1
      funext i
      rw [ih,List.map_map]
      apply List.map_congr_left
      intro j _
      exact (extend mask d b u i j).symm
    · have h := (d 0).property
      have one : (d 0).val = 1 := by omega
      rw [forced one,List.flatMap_cons,List.flatMap_nil,List.append_nil,ih,List.map_map]
      apply List.map_congr_left
      intro j _
      rw [Function.comp_apply,extend]
      simp [child,one]

end ATL.Complexity.RankOrder
