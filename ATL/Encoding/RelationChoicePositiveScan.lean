import ATL.Encoding.RelationChoicePositiveWriter

/-! All positive claims in predecessor order. Only the physical loop
uses positivity of the machine deadline. The cut also holds at zero. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

open NestedAddress
variable (M : Machine n a) (B : ClaimGame.Board n a H)

def block := (ids n a H).flatMap (Rows.row (sideGraph M B false))

def written := SeedScan.written M B ++ block M B

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (stop n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [SeedScan.split,SeedScan.rest,schedule n a H,List.flatMap_append]
  simp only [written,block,rest,List.append_assoc]

theorem zero (board : ClaimGame.Board n a 0) :
    written M board = SeedScan.written M board ∧ stop n a 0 = vertexCount n a 0 := by
  simp [written,block,empty,stop,ChallengeRows.count,SeedScan.zero_end]

def emit (k : Nat) := NestedAddress.scan (cellsCode M k).farther (PairLimit.program k)

theorem block_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0)
    (board : ClaimGame.Board n a D) :
    Call I (offset c 6 w) (emit M k) t t true (block M board) := by
  rw [block,ids,List.flatMap_assoc]
  apply scan_run _ (PairLimit.boundary cap.old) h
  intro j u saved
  have home := saved.valid.neighbours 5 (by decide)
  exact farther home home (cells_run M cap board j saved.bank)

def machine (c k : Nat) := (SeedScan.machine M c k).chain (emit M k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      RootTags.Printed (machine M c k) c k w (written M (M.circle (deadline k w.length) w)) := by
  obtain ⟨c,all⟩ := SeedScan.complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,h.append (fun bank => block_run M cap bank _)⟩

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (written M (M.circle (height k w) w)).length) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+7*(3*c+2),fun w => ?_⟩
  obtain ⟨d,halt,out,_,_,_,bound⟩ := (all w).2
  refine ⟨d,halt,Nat.le_trans bound (RootTags.space_bound c w),?_⟩
  change _ = (reductionWord M k w).take (written M (M.circle (height k w) w)).length
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact out

end ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
