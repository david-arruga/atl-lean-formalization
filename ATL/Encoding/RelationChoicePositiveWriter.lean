import ATL.Encoding.RelationChoicePositiveTags

/-! Keep the predecessor pair in the bank. Only the label band and
the two source addresses advance by a whole circular time slice. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

/-- Moving a width of groups to the left margin leaves HW live groups. -/
def band (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) : Pins.Band :=
  let p := Pins.claimBand x u
  {p with left := {p.left with constant := p.left.constant + 4*p.size},
          groups := ⟨4,0,0⟩}

theorem band_eq (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) (H : Nat) :
    (band x u).left.eval H =
      (Pins.claimBand x u).left.eval H + (Pins.claimBand x u).size * Circular.width H ∧
    (band x u).groups.eval H = ChallengeRows.count H := by
  simp only [band,Quadratic.eval,ChallengeRows.count,Circular.width]
  constructor <;> grind

theorem band_ok (j : Fin (ChallengeRows.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) :
    Pins.ValidBand (band x u) H j.val (entryCount n a H) (tagId (StateRows.claim (pair j) x) u) := by
  have ok := Pins.claim_band (pair j) x u
  obtain ⟨left,groups⟩ := band_eq x u H
  refine ⟨by rw [groups]; exact j.isLt,ok.localBit,?_,?_⟩
  · rw [ok.index,left,pair]
    simp only [band,Nat.mul_add,Nat.add_assoc]
  · have count : (Pins.claimBand x u).groups.eval H = Circular.width H + ChallengeRows.count H := by
      change limit.eval H = _
      rw [limit_eq,PairTraversal.count,Nat.succ_mul,Nat.add_comm]
      rfl
    rw [ok.total,left,groups,count,Nat.mul_add]
    simp only [band,Nat.add_assoc]

def advance (p : Address) : Address :=
  {p with clock := p.clock + 4*p.stride, bias := p.bias + 4*p.stride}

theorem advance_eq (p : Address) (n a H j : Nat) :
    (advance p).eval n a H j = p.eval n a H (Circular.width H + j) := by
  simp only [advance,Address.eval,Circular.width]
  grind

def plan (x : Fin (cellCount n a)) : Plan :=
  ⟨advance (claimPlan x).question,advance (claimPlan x).first⟩

theorem plan_ok (j : Fin (ChallengeRows.count H)) (x : Fin (cellCount n a)) :
    Correct (plan x) (StateRows.claim (pair j) x) j.val := by
  have ok := claim_ok (pair j) x
  constructor
  · rw [ok.ask,plan,advance_eq]
    rfl
  · intro u
    rw [ok.pins,plan,advance_eq]
    rfl

variable (M : Machine n a)

def code (k : Nat) (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) :=
  let pinCode := fun b => Pins.writePin n a k (band x u) (destination M x u b)
  HardAtomPrint.seq (pinCode false) (HardAtomPrint.seq (pinCode true)
    (Questions.fixedMenu n a k (tripleCount n a) (plan x) u.val))

theorem three_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (j : Fin (ChallengeRows.count D)) (bank : Bank c k w t j.val)
    (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) :
    Call I J (code M k x u) t t true
      ((SeedTags.ids (pair j) x u).flatMap (Rows.row (sideGraph M board false))) := by
  simp only [SeedTags.ids,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have pinCode := fun b => Pins.writePin_run M cap bank board b (band_ok j x u)
    (destination_eq M board j x u b)
  exact seq_run (pinCode false) (seq_run (pinCode true)
    (Questions.fixed_run M cap bank board (plan_ok j x) u))

def cellsCode (k : Nat) :=
  series (fun x => series (code M k x) (List.finRange (tripleCount n a)))
    (List.finRange (cellCount n a))

theorem cells_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (j : Fin (ChallengeRows.count D)) (bank : Bank c k w t j.val) :
    Call I J (cellsCode M k) t t true
      ((SeedTags.indices n a (pair j)).flatMap (Rows.row (sideGraph M board false))) := by
  rw [SeedTags.indices,List.flatMap_assoc]
  apply series_run
  intro x
  rw [List.flatMap_assoc]
  exact series_run _ _ _ (three_run M cap board j bank x)

theorem empty (n a : Nat) : ids n a 0 = [] := by
  rfl

end ATL.Encoding.Listed.Relation.ChoiceGraph.PositiveTags
