import ATL.Encoding.RelationChoicePlans

/-! Claim pairs include time zero. Challenge pairs stop one entire
circular width earlier. Both loops restore the address register. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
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

def limit : StateCount.Quadratic := ⟨4,4,0⟩

theorem limit_eq (H : Nat) : limit.eval H = PairTraversal.count H := by
  simp only [limit,StateCount.Quadratic.eval,PairTraversal.count,Circular.width]
  grind

def check (k : Nat) :=
  Control.branch (limit.code k).farther (fun _ =>
    Control.branch (PairLimit.compareAt k) PairLimit.reset)

theorem boundary (cap : Root.Fits n a c k w) :
    RootLoop.Boundary c k w (check k) (PairTraversal.count D) := by
  have pos : 0 < cellCount n a := Nat.mul_pos (by omega) (by omega)
  have old := cap.old
  have fit : PairTraversal.count D < 2^W := by
    have e := Nat.le_mul_of_pos_right (PairTraversal.count D) pos
    rw [← ClaimRows.block_size] at e
    unfold Stream.ceiling stateCount at old
    omega
  refine ⟨PairTraversal.count_pos _,fit,?_⟩
  intro u j bank
  apply PairLimit.checkLoaded bank
  obtain ⟨ds,len,val,run⟩ := limit.load I bank.ready (by rwa [limit_eq])
  rw [limit_eq] at val
  exact ⟨ds,len,val,farther (bank.valid.neighbours 4 (by decide))
    ((bank.valid.replace ⟨3,by decide⟩ ds len).neighbours 4 (by decide)) (quiet run)⟩

def claimGroup (n a : Nat) (q : Fin (PairTraversal.count H)) :=
  (List.finRange (cellCount n a)).flatMap fun x => triple (claim q x) false

def challengeGroup (n a : Nat) (q : Fin (ChallengeRows.count H)) :=
  (List.finRange (tripleCount n a)).flatMap fun x => triple (challenge q x) true

def writeClaims (n a k : Nat) :=
  series (fun x => three n a k (tripleCount n a) (claimPlan (n := n) (a := a) x) false)
    (List.finRange (cellCount n a))

def writeChallenges (n a k : Nat) :=
  series (fun x => three n a k 3 (challengePlan (n := n) (a := a) x) true)
    (List.finRange (tripleCount n a))

theorem claim_emit (cap : Root.Fits n a c k w) :
    RootLoop.Emits c k w (writeClaims n a k) (claimGroup (H := D) n a) := by
  intro q u bank
  unfold writeClaims claimGroup
  apply series_run
  intro x
  exact three_run cap bank (claim_ok q x) false

theorem challenge_emit (cap : Root.Fits n a c k w) :
    RootLoop.Emits c k w (writeChallenges n a k) (challengeGroup (H := D) n a) := by
  intro q u bank
  unfold writeChallenges challengeGroup
  apply series_run
  intro x
  exact three_run cap bank (challenge_ok q x) true

def block (n a H : Nat) :=
  (List.finRange (PairTraversal.count H)).flatMap (claimGroup n a) ++
  (List.finRange (ChallengeRows.count H)).flatMap (challengeGroup n a)

def code (n a k : Nat) :=
  HardAtomPrint.seq (RootLoop.walk (writeClaims n a k) (check k))
    (RootLoop.walk (writeChallenges n a k) (PairLimit.program k))

theorem block_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0) :
    Call I J (code n a k) t t true (block n a D) :=
  seq_run (RootLoop.run_with (claim_emit cap) (boundary cap) bank)
    (RootLoop.run_with (challenge_emit cap) (PairLimit.boundary cap.old) bank)

end ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
