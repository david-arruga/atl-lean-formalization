import ATL.Satisfiability.BranchingRows
import ATL.Satisfiability.BranchingEncoding

/-! Compare both witnesses with a table retaining the root menu but
merging the destination for 11 into the one for 00. -/
namespace ATL.Checks.Branching
open ATL.Branching ATL.Encoding

def sizes (k : Nat) (pos : 0 < k) :=
  ((tree pos).decode.nodeCount, (tree pos).maskCount * k, (encodeFormula (input pos)).length,
    (sparse pos).transitionCount)

theorem sizes_small :
    [sizes 1 (by decide), sizes 2 (by decide), sizes 3 (by decide), sizes 4 (by decide)] =
    [(9,2,35,3), (22,8,84,7), (35,18,143,15), (48,32,202,31)] := by
  decide +kernel

theorem two : 0 < 2 := by decide

def merged : FiniteCGS 2 4 2 :=
  { sparse two with
    transition := fun s j =>
      let t := (sparse two).transition s j
      if t = 3 then 0 else t }

theorem same_count : merged.transitionCount = (sparse two).transitionCount := rfl

theorem missing : ¬ merged.toModel.Satisfies (tree two).decode (root 2) := by
  intro sat
  have bound := branching_bound merged.toModel (root 2) two sat [0,1,2] (by
    rintro _ ⟨j, rfl⟩
    change (if (sparse two).transition (root 2) j = 3 then (0 : Fin 4)
      else (sparse two).transition (root 2) j) ∈ [0,1,2]
    exact (by decide : ∀ t : Fin 4, (if t = 3 then 0 else t) ∈ [0,1,2]) _)
  exact (by decide : ¬ 2^2 ≤ [0,1,2].length) bound

def reports : List Bool :=
  let f := tree two
  let s := root 2
  [f.check (table two) (fun s a => inferInstanceAs (Decidable (MoveTable.profileOfIndex two (n := 2) s a = 1))) s,
   f.check (sparse two) (fun s a => inferInstanceAs (Decidable (MoveTable.profileOfIndex two (n := 2) s a = 1))) s,
   f.check merged (fun s a => inferInstanceAs (Decidable (MoveTable.profileOfIndex two (n := 2) s a = 1))) s]

theorem check_tables : reports = [true, true, false] := by decide +kernel

/-- info: [true, true, false] -/
#guard_msgs in
#eval reports

end ATL.Checks.Branching
