import ATL.Complexity.SATProfileDirect

/-! Digit-local decoding for the universal signed-profile test.
The spare digit 2m repeats the negative vote for slot zero. -/
namespace ATL.Complexity.SATProfileGuard
open Encoding SATVoteGuard SATVoteDecode SATProfileDirect TypeElimination.Voting

def localVote (m d : Nat) : Sum Nat Nat :=
  if d < m then .inl d else if d < m+m then .inr (d-m) else .inr 0

def votes (n m : Nat) (ds : List Nat) : Votes n :=
  fun a => localVote m (ds[a.val]?.getD 0)

theorem decode {n m : Nat} (hm : 0 < m) (d : Digits n m) :
    votes n m (SATVoteDigits.values d) = raw (direct hm d) := by
  funext a
  simp only [votes,SATVoteDigits.read,Option.getD_some,localVote,raw,direct,vote]
  split <;> first | rfl | split <;> rfl

variable (x : FormulaInput)
local notation "m" => List.length (slots x.tree)

def guards (ds : List Nat) : SATSlotRule.Guards := fun _ l sign =>
  let i := SATRankOrder.rank x l
  let c := coalition x.players ((slots x.tree).map SATVoteSlots.code) i
  let v := votes x.players m ds
  if sign then decide (positive c v i) else decide (negative c v i)

theorem correct (hm : 0 < m) (d : RootDigits x.tree) :
    SATSlotRule.Correct x (guards x (SATVoteDigits.values d)) (direct hm d) := by
  intro g l hit j e
  simp only [guards,SATRankIndex.index x l g hit j e,decode hm d,coal,
    if_true,Bool.false_eq_true,if_false,decide_eq_true_eq]
  exact ⟨pos (ownerOf x.tree) _ j,neg (ownerOf x.tree) _ j⟩

end ATL.Complexity.SATProfileGuard
