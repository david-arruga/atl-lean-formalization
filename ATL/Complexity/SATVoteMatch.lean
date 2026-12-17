import ATL.Complexity.SATVoteGuard

/-! Compare both signed obligations against lists of encoded formulas. -/
namespace ATL.Complexity.SATVoteMatch
open Encoding SATIntervals SATVoteSlots SATVoteDecode SATVoteGuard TypeElimination.Voting
variable {n p : Nat}

def test (ss parent child : List Word) (v : Votes n) (i : Nat) :=
  let w := atSlot ss i
  let c := coalition n ss i
  let b := body n w
  decide ((w ∈ parent → positive c v i → b ∈ child) ∧
    (negate w ∈ parent → negative c v i → flipBody b ∈ child))

def run (m : Nat) (ss parent child : List Word) (v : Votes n) :=
  (List.finRange m).all fun i => test ss parent child v i.val

theorem member (f : InputFormula n p) (xs : List (InputFormula n p)) :
    payload f ∈ xs.map payload ↔ f ∈ xs := by simp [payload_inj]

variable (f : InputFormula n p) (u w : List (InputFormula n p)) (v : RootProfile f)

theorem entry (i : Fin (slots f).length) :
    test ((slots f).map code) (u.map payload) (w.map payload) (raw v) i.val = true ↔
      let s := (slots f)[i.val]
      (.next s.1 s.2 ∈ u → (∀ a : Fin n, s.1[a.val] = true → v a = .inl i) → s.2 ∈ w) ∧
      (.neg (.next s.1 s.2) ∈ u → negativeMatch (ownerOf f) v i → opposite s.2 ∈ w) := by
  simp only [test,decide_eq_true_eq,lookup,coal,(fields _).2,SATVoteSlots.flip]
  have e (s : Slot n p) : negate (code s) = payload (.neg (.next s.1 s.2)) := rfl
  simp only [e]
  simp only [code,member]
  exact and_congr (imp_congr_right (fun _ => imp_congr_left (pos (ownerOf f) v i)))
    (imp_congr_right (fun _ => imp_congr_left (neg (ownerOf f) v i)))

theorem exact_match :
    run ((slots f).map code).length ((slots f).map code) (u.map payload) (w.map payload) (raw v) = true ↔
      Matches f u w v := by
  rw [List.length_map]
  simp only [run,List.all_eq_true,List.mem_finRange,true_implies,entry]
  constructor
  · intro h
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  · intro h i
    exact ⟨h.positive i,h.negative i⟩

end ATL.Complexity.SATVoteMatch
