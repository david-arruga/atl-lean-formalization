import ATL.Encoding.RelationChoiceAddress

/-! Emit both terminal triples at the same six-slot boundary. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "L" => offset c 3 w
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
open Addressed HardAtomPrint

def address (n a : Nat) (loss question : Bool) : Address :=
  let u := 12*((3+a)*n)
  ⟨true,u,0,0,u + 3*loss.toNat + (if question then 2 else 0)⟩

theorem address_eq (n a H : Nat) (loss question : Bool) :
    (target n a H loss question).val = (address n a loss question).eval n a H 0 := by
  rw [target_val]
  simp only [address,Address.eval,rootCount,Circular.width,if_true,Nat.mul_zero,Nat.zero_mul]
  generalize (3+a)*n = x
  grind

def extraCode (n a k : Nat) (loss : Bool) (j : Fin 3) :=
  if j = 0 then fieldCode n a k ⟨false,0,0,0,start loss+2⟩ else pureFlag true

theorem extra_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0)
    (loss : Bool) (j : Fin 3) :
    Call I J (extraCode n a k loss j) t t true
      (if j = 0 then dest (sourceId n a D loss 2) else []) := by
  unfold extraCode
  split
  · exact Addressed.field_run cap bank _ _ (by rw [source_val]; simp [Address.eval])
  · exact quiet (pure_exec true (Nat.le_refl J))

def program (n a k : Nat) (loss : Bool) (j : Fin 3) :=
  HardAtomPrint.seq (HardAtomPrint.seq
    (labelCode n a k (loss && j == 1) (if j = 0 then 2 else 1))
    (extraCode n a k loss j)) (fieldCode n a k (address n a loss (decide (j ≠ 2))))

theorem run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0)
    (loss : Bool) (j : Fin 3) :
    Call I J (program n a k loss j) t t true (fields n a D loss j) :=
  seq_run (seq_run (label_run cap bank _ _) (extra_run cap bank loss j))
    (Addressed.field_run cap bank _ _ (address_eq n a D loss (decide (j ≠ 2))))

def threeRows (n a k : Nat) (loss : Bool) :=
  HardAtomPrint.seq (HardAtomPrint.seq (program n a k loss 0) (program n a k loss 1))
    (program n a k loss 2)

theorem three_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0) (loss : Bool) :
    Call I J (threeRows n a k loss) t t true (triple n a D loss) :=
  seq_run (seq_run (run cap bank loss 0) (run cap bank loss 1)) (run cap bank loss 2)

def machine (n a c k : Nat) :=
  (Root.machine n a c k).chain
    (HardAtomPrint.seq (threeRows n a k false) (threeRows n a k true)).runOn

theorem complete (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      Root.Printed (machine n a c k) c k w (written n a (deadline k w.length)) := by
  obtain ⟨c,all⟩ := Root.complete n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,h.append (fun bank => seq_run (three_run cap bank false) (three_run cap bank true))⟩

theorem prefix_space (M : Machine n a) (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take (written n a (height k w)).length) := by
  obtain ⟨c,all⟩ := complete n a k
  apply Root.logSpace (k := k)
  refine ⟨c,_,machine n a c k,fun w => ?_⟩
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact (all w).2

end ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal
