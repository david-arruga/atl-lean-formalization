import ATL.Encoding.RelationChoiceChallengePins

/-! Finish the first table with all three branch tags for each
challenge. The terminal state of the transducer retains both zero counters. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

open NestedAddress
variable (M : Machine n a)

def code (k : Nat) (x : Fin (tripleCount n a)) (u : Fin 3) :=
  let pin := pinCode (n := n) (a := a) k x u
  HardAtomPrint.seq (pin false) (HardAtomPrint.seq (pin true)
    (Questions.fixedMenu n a k 3 (challengePlan (n := n) (a := a) x) u.val))

theorem three_run (cap : Root.Fits n a c k w)
    (j : Fin (ChallengeRows.count D)) (bank : Bank c k w t j.val)
    (x : Fin (tripleCount n a)) (u : Fin 3) :
    Call I J (code (n := n) (a := a) k x u) t t true
      ((ids (n := n) (a := a) j x u).flatMap (Rows.row (sideGraph M (M.circle D w) false))) := by
  simp only [ids,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have pin := pin_run M cap j bank x u
  exact seq_run (pin false) (seq_run (pin true)
    (Questions.fixed_run M cap bank (M.circle D w) (challenge_ok (n := n) (a := a) j x) u))

def groupCode (n a k : Nat) :=
  series (fun x => series (code (n := n) (a := a) k x) (List.finRange 3))
    (List.finRange (tripleCount n a))

theorem group_run (cap : Root.Fits n a c k w)
    (j : Fin (ChallengeRows.count D)) (bank : Bank c k w t j.val) :
    Call I J (groupCode n a k) t t true
      ((indices n a j).flatMap (Rows.row (sideGraph M (M.circle D w) false))) := by
  rw [indices,List.flatMap_assoc]
  apply series_run
  intro x
  rw [group,List.flatMap_assoc]
  exact series_run _ _ _ (three_run M cap j bank x)

def emit (n a k : Nat) := NestedAddress.scan (groupCode n a k).farther (PairLimit.program k)

theorem block_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call I (offset c 6 w) (emit n a k) t t true (block M (M.circle D w)) := by
  rw [block,allIds,List.flatMap_assoc]
  apply scan_run _ (PairLimit.boundary cap.old) h
  intro j u saved
  have home := saved.valid.neighbours 5 (by decide)
  exact farther home home (group_run M cap j saved.bank)
def machine (c k : Nat) := (PositiveTags.machine M c k).chain (emit n a k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      RootTags.Printed (machine M c k) c k w (written M (M.circle (deadline k w.length) w)) := by
  obtain ⟨c,all⟩ := PositiveTags.complete M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,h.append (fun bank => block_run M cap bank)⟩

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

end ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
