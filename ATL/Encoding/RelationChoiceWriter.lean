import ATL.Encoding.RelationChoiceBody

/-! One transducer for both comparison modes and all positive player caps. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

open NestedAddress QuadraticOutput
variable (M : Machine n a)

def suffixCode (k : Nat) := HardAtomPrint.seq (frameCode n a k) (bodyCode M k)

theorem suffix_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call I (offset c 6 w) (suffixCode M k) t t true
      (frame M (M.circle D w) ++ body M (M.circle D w)) :=
  seq_run (frame_run M cap h _) (body_run M cap h)

def machine (c k : Nat) := (ChallengeTags.machine M c k).chain (suffixCode M k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      RootTags.Printed (machine M c k) c k w (reductionWord M k w) := by
  obtain ⟨c,all⟩ := ChallengeTags.complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  rw [reductionWord,output_eq]
  exact ⟨cap,h.append (fun bank => suffix_run M cap bank)⟩

theorem computes (k : Nat) :
    ∃ c : Nat, (machine M c k).Computes (reductionWord M k)
      (fun m => (4+7*(3*c+2))*(m+2).log2) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := (all w).2
  exact ⟨d,halt,Nat.le_trans bound (RootTags.space_bound c w),out⟩

theorem logSpace (k : Nat) : LogSpaceMap (reductionWord M k) := by
  obtain ⟨c,h⟩ := computes M k
  exact ⟨_,1,machine M c k,4+7*(3*c+2),h⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
