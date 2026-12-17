import ATL.Complexity.SATAdapterDecision

/-! Test the direction of a pending claim with the same signed
votes as the live-row visitor. No digit can trigger a missing slot. -/
namespace ATL.Complexity.SATWitnessTrigger
open Encoding TypeElimination.Voting SATVoteGuard SATProfileDirect

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
local notation "m" => List.length (slots x.tree)

def hit (ds : List Nat) :=
  let v := SATProfileGuard.votes x.players m ds
  (List.finRange m).any fun i =>
    let s := (slots x.tree)[i.val]
    match e with
    | .reach c a b => decide (s = (c, .until c a b)) && decide (positive s.1 v i.val)
    | .escape c a => decide (s = (c, .always c a)) && decide (negative s.1 v i.val)

theorem missing (z : m = 0) (ds : List Nat) : hit x e ds = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,_⟩ := List.any_eq_true.mp h
  have := i.isLt
  omega

theorem decoded (hm : 0 < m) (d : RootDigits x.tree) :
    hit x e (SATVoteDigits.values d) = Eventuality.triggers x.tree e (direct hm d) := by
  unfold hit Eventuality.triggers
  rw [SATProfileGuard.decode hm d]
  dsimp only
  congr 1
  funext i
  cases e with
  | reach c a b =>
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    apply and_congr_right
    intro eq
    have h := SATVoteGuard.pos (ownerOf x.tree) (direct hm d) i
    unfold ownerOf at h
    rw [eq] at h ⊢
    exact h
  | escape c a =>
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact and_congr_right fun _ => SATVoteGuard.neg (ownerOf x.tree) (direct hm d) i

end ATL.Complexity.SATWitnessTrigger
