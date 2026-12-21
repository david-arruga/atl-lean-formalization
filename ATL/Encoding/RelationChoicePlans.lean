import ATL.Encoding.RelationChoiceState
import ATL.Complexity.PairLimit

/-! Resolve all variable addresses in the two blocks of state rows.
A pair counter ranges over time and circular position. Cells, triples
and menu offsets are finite parameters of the source signature. -/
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

def claim (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a)) : Node n a H :=
  .claim (ClaimRows.time q) (ClaimRows.address q) ((cells n a).decode x)

def challenge (q : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) : Node n a H :=
  .challenge (ChallengeRows.time q) (ChallengeRows.address q) ((triples n a).decode x)

def tagId (s : Node n a H) (u : Fin (menu s)) :=
  ((tags n a H).encode ⟨s,(ClaimGame.choices s).decode u⟩).val

theorem claim_tag (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a))
    (u : Fin (menu (claim q x))) :
    tagId (claim q x) u = rootCount n a H + 2 +
      (tripleCount n a * (cellCount n a*q.val+x.val) + u.val) := by
  unfold tagId tags
  dsimp only
  erw [Root.cast_val _ _ (by rfl),Root.cast_val _ _ (by exact Nat.add_assoc _ _ _)]
  change rootCount n a H + (2 + (tripleCount n a *
    (Circular.width H * cellCount n a * (ClaimRows.time q).val +
      (cellCount n a * (ClaimRows.address q).val +
      ((cells n a).encode ((cells n a).decode x)).val)) +
      ((triples n a).encode ((triples n a).decode u)).val)) = _
  erw [Numbering.encode_decode,Numbering.encode_decode]
  have e : Circular.width H * (ClaimRows.time q).val + (ClaimRows.address q).val = q.val :=
    PairTraversal.index_coords H q.val
  rw [← e,Nat.mul_add (cellCount n a),Nat.mul_comm (Circular.width H),Nat.mul_assoc]
  simp only [Nat.add_assoc,Nat.mul_assoc]

theorem challenge_tag (q : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a))
    (u : Fin (menu (challenge q x))) :
    tagId (challenge q x) u = rootCount n a H + 2 + claims n a H * tripleCount n a +
      (3 * (tripleCount n a*q.val+x.val) + u.val) := by
  unfold tagId tags
  dsimp only
  erw [Root.cast_val _ _ (by rfl),Root.cast_val _ _ (by exact Nat.add_assoc _ _ _)]
  change rootCount n a H + (2 + (claims n a H * tripleCount n a + (3 *
    (Circular.width H * tripleCount n a * (ChallengeRows.time q).val +
      (tripleCount n a * (ChallengeRows.address q).val +
      ((triples n a).encode ((triples n a).decode x)).val)) +
      (branches.encode (branches.decode u)).val))) = _
  erw [Numbering.encode_decode,Numbering.encode_decode]
  have e : Circular.width H * (ChallengeRows.time q).val + (ChallengeRows.address q).val = q.val :=
    Nat.div_add_mod _ _
  rw [← e,Nat.mul_add (tripleCount n a),Nat.mul_comm (Circular.width H),Nat.mul_assoc]
  simp only [Nat.add_assoc,Nat.mul_assoc]

def rootFactor (n a : Nat) := 12*((3+a)*n)

def claimPlan (x : Fin (cellCount n a)) : Plan :=
  ⟨⟨false,0,0,3*cellCount n a,11+3*x.val⟩,
   ⟨true,rootFactor n a,0,3*tripleCount n a*cellCount n a,
     rootFactor n a+6+3*tripleCount n a*x.val⟩⟩

def challengePlan (x : Fin (tripleCount n a)) : Plan :=
  let c := 3 * cellCount n a
  let d := c * tripleCount n a
  let b := rootFactor n a + 4*d
  ⟨⟨false,4*c,c,3*tripleCount n a,11+4*c+3*x.val⟩,
   ⟨true,b,d,9*tripleCount n a,b+6+9*x.val⟩⟩

theorem claim_ok (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a)) :
    Correct (claimPlan x) (claim q x) q.val := by
  constructor
  · rw [id_val]
    have eq : ((states n a H).encode (claim q x)).val =
        3 + cellCount n a * q.val + x.val := ClaimRows.number q x
    rw [eq]
    simp only [claimPlan,Address.eval,Bool.false_eq_true,if_false]
    grind
  · intro u
    change stateCount n a H * 3 + 3 * tagId (claim q x) u = _
    rw [claim_tag]
    simp only [claimPlan,Address.eval,rootFactor,rootCount,Circular.width,if_true,Nat.mul_zero,
      Nat.zero_mul]
    grind

theorem challenge_ok (q : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a)) :
    Correct (challengePlan x) (challenge q x) q.val := by
  constructor
  · rw [id_val]
    have eq : ((states n a H).encode (challenge q x)).val =
        ChallengeRows.start n a H + tripleCount n a * q.val + x.val := ChallengeRows.number q x
    rw [eq]
    simp [challengePlan,Address.eval,ChallengeRows.start,claims,Circular.width]
    grind
  · intro u
    change stateCount n a H * 3 + 3 * tagId (challenge q x) u = _
    rw [challenge_tag]
    simp only [challengePlan,Address.eval,rootFactor,rootCount,claims,Circular.width,if_true]
    grind

end ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
