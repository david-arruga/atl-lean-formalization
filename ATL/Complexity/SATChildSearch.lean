import ATL.Complexity.SATChildAny

/-! Connect the physical existential scan to the one-profile decision. -/
namespace ATL.Complexity.SATChildSearch
open Encoding SATCanvas SATBankTape SATTableCounter SATChoices SATLive
open SATChildView DecisionLink SATVoteSearch SATVoteDecode SATIntervals TypeElimination

def matchesRow (n : Nat) (ss parent : List Word) (ds : List Nat) (row : List Word) :=
  ss.isEmpty || SATVoteMatch.run ss.length ss parent row (sign n ss ds)

theorem any_row (n : Nat) (ss parent : List Word) (ds : List Nat) (rs : List (List Word)) :
    rs.any (matchesRow n ss parent ds) = child n ss parent rs ds := by
  unfold child
  split
  · rename_i h; cases rs <;> simp [matchesRow,h]
  · rename_i h; unfold matchesRow; simp [h]

variable (x : FormulaInput) (v : Word)
def encode (w : Word) := (pick (closure x.tree) w).map payload

theorem dense : (pick (masks (dim x)) v).map (encode x) =
    (rows x v).map (List.map payload) := by
  rw [rows,SATLive.candidates,← SATChoices.transfer,List.map_map]
  rfl

variable (p d : Word) (ds : List Nat)

def accepts := matchesRow x.players ((Voting.slots x.tree).map SATVoteSlots.code) (encode x p) ds

theorem decision :
    (pick (masks (dim x)) v).any (accepts x p ds ∘ encode x) =
      child x.players ((Voting.slots x.tree).map SATVoteSlots.code)
        (encode x p) ((rows x v).map (List.map payload)) ds := by
  rw [← dense,← any_row,List.any_map]
  rfl

variable {m : Nat} (M : Machine m SATChildView.width) (C : Nat)
local notation "s" => SATChildView.clean (atRow x p v d)

theorem profile (ok : Fits x v) (j : Voting.RootDigits x.tree)
    (test : SATChildAny.Visitor M x p v d
      (accepts x p (SATVoteDigits.values j) ∘ encode x) C) :
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length C,
      Call (SATChildAny.machine M) (-3) s t
        (Voting.selectChild x.tree (pick (closure x.tree) p) (rows x v) j).isSome (-3) s := by
  obtain ⟨t,le,path⟩ := SATChildAny.call _ _ _ _ _ _ _ ok test
  rw [decision,encode,exists_child] at path
  exact ⟨t,le,path⟩

theorem no_slots (ok : Fits x v) (empty : Voting.slots x.tree = [])
    (j : Voting.RootDigits x.tree) :
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length 0,
      Call (SATChildAny.machine (DecisionSeq.stop SATChildView.width true)) (-3) s t
        (Voting.selectChild x.tree (pick (closure x.tree) p) (rows x v) j).isSome (-3) s := by
  apply profile _ _ _ _ _ _ ok j
  intro u w _ _
  simp only [Function.comp_apply,accepts,matchesRow,empty,List.map_nil,List.isEmpty_nil,
    Bool.true_or]
  exact ⟨0,Nat.le_refl _,DecisionSeq.stopped ..⟩

end ATL.Complexity.SATChildSearch
