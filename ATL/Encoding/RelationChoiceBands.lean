import ATL.Encoding.RelationChoiceHot

/-! The four consecutive tag ranges. For a live group, only its
finite inner menu is unrolled in the control. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Pins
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
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors

def remaining (n a b : Nat) : Quadratic :=
  ⟨4*(cellCount n a * tripleCount n a + tripleCount n a * 3),
   4*(cellCount n a * tripleCount n a),b⟩

theorem remaining_eq (n a b H : Nat) :
    (remaining n a b).eval H = claims n a H * tripleCount n a + challenges n a H * 3 + b := by
  simp only [remaining,Quadratic.eval,claims,challenges,Circular.width]
  generalize cellCount n a = C
  generalize tripleCount n a = T
  grind

theorem inside_lt {x y : Nat} (i : Fin x) (q : Fin y) : y*i.val+q.val < x*y := by
  have h := Nat.mul_le_mul_left y i.isLt
  rw [Nat.mul_succ,Nat.mul_comm y x] at h
  omega

def rootBand (s : Fin (3+a)) (q : Fin n) : Band :=
  ⟨⟨0,0,0⟩,⟨0,4,0⟩,remaining n a 2,(3+a)*n,n*s.val+q.val⟩

theorem root_band (i : Circular.Index H) (s : Fin (3+a)) (q : Fin n) :
    ValidBand (rootBand (a := a) s q) H i.val (entryCount n a H)
      (tagId (.root : Node n a H) (moveId i s q)) := by
  constructor
  · have e := i.isLt
    simp only [rootBand,Quadratic.eval,Circular.width] at *
    grind
  · exact inside_lt s q
  · unfold tagId
    erw [Root.tag_id,move_number]
    simp [rootBand,Quadratic.eval]
  · simp only [rootBand,entryCount,remaining_eq,rootCount,Circular.width]
    simp only [Quadratic.eval]
    grind

def terminalBand (n a : Nat) (loss : Bool) : Band :=
  ⟨Root.arity n a false,⟨0,0,1⟩,remaining n a 0,2,loss.toNat⟩

theorem terminal_band (n a H : Nat) (loss : Bool) :
    ValidBand (terminalBand n a loss) H 0 (entryCount n a H)
      ((tags n a H).encode ⟨Terminal.state n a H loss,Terminal.sole n a H loss⟩).val := by
  constructor
  · simp [terminalBand,Quadratic.eval]
  · cases loss <;> simp [terminalBand]
  · simp [terminalBand,Terminal.tag_val,Root.arity_eq]
  · simp only [terminalBand,entryCount,remaining_eq,Root.arity_eq]
    simp [Quadratic.eval]

def claimBand (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) : Band :=
  ⟨⟨0,4*((3+a)*n),2⟩,StateRows.limit,⟨12*tripleCount n a,0,0⟩,
    cellCount n a * tripleCount n a,tripleCount n a * x.val + u.val⟩

theorem claim_band (i : Fin (PairTraversal.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) :
    ValidBand (claimBand x u) H i.val (entryCount n a H) (tagId (StateRows.claim i x) u) := by
  constructor
  · simpa only [claimBand,limit_eq] using i.isLt
  · exact inside_lt x u
  · erw [claim_tag]
    simp only [claimBand,rootCount,Circular.width,Quadratic.eval]
    grind
  · simp only [claimBand,entryCount,StateRows.limit,Quadratic.eval,rootCount,Circular.width,claims,
      challenges]
    generalize cellCount n a = C
    generalize tripleCount n a = T
    grind

def challengeBand (x : Fin (tripleCount n a)) (u : Fin 3) : Band :=
  let v := cellCount n a * tripleCount n a
  ⟨⟨4*v,4*((3+a)*n+v),2⟩,⟨4,0,0⟩,⟨0,0,0⟩,tripleCount n a*3,3*x.val+u.val⟩

theorem challenge_band (i : Fin (ChallengeRows.count H)) (x : Fin (tripleCount n a))
    (u : Fin 3) :
    ValidBand (challengeBand (n := n) (a := a) x u) H i.val (entryCount n a H)
      (tagId (challenge i x) u) := by
  constructor
  · have e := i.isLt
    simp only [challengeBand,ChallengeRows.count,Quadratic.eval,Circular.width] at *
    grind
  · exact inside_lt x u
  · erw [challenge_tag]
    simp only [challengeBand,claims,Quadratic.eval,rootCount,Circular.width]
    generalize x.val = v
    generalize cellCount n a = C
    generalize tripleCount n a = T
    grind
  · simp only [challengeBand,entryCount,Quadratic.eval,rootCount,Circular.width,claims,challenges]
    generalize cellCount n a = C
    generalize tripleCount n a = T
    grind

end ATL.Encoding.Listed.Relation.ChoiceGraph.Pins
