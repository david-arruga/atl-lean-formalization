import ATL.Complexity.ImplicitChallengeArena

/-! The only recursive occurrence sits under a deterministic negative challenge. The left operand is an atom in both wire conventions. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def query (m l : Nat) : Nat → InputFormula (m+1) 3
  | 0 => .atom 0
  | n+1 => .until (mask m l) (.atom 2)
      (.disj (.atom 0) (.neg (.disj (.neg (.atom 1)) (.neg (.next (mask m l) (.neg (query m l n)))))))

variable {S : Type} (M : Model (Fin (m+1)) S (Fin 3))

def truth (l n : Nat) := ATSWide.meaning M (ATSWide.read (query m l n))

theorem same (l n : Nat) : M.Satisfies (query m l n).decode = truth M l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : M.Satisfies (.next (InputFormula.members (mask m l)) (.neg (query m l n).decode)) =
        M.cpre (InputFormula.members (mask m l)) (fun s => ¬truth M l n s) := by
      funext s
      apply propext
      rw [Model.satisfies_next_iff_cpre,← ih]
      rfl
    simp only [query,InputFormula.decode,truth,ATSWide.read,ATSWide.marked,Bool.false_eq_true,if_false,
      ATSWide.meaning]
    unfold truth at e
    funext s
    simp only [Model.Satisfies,Model.Enforces,Game.reachUntil] at *
    rw [← e]

theorem unfoldTruth (l n : Nat) (s : S) :
    truth M l (n+1) s ↔ (M.label s 0 ∨ (M.label s 1 ∧
      M.cpre (InputFormula.members (mask m l)) (fun t => ¬truth M l n t) s)) ∨
      (M.label s 2 ∧ M.cpre (InputFormula.members (mask m l)) (truth M l (n+1)) s) := by
  simp only [truth,query,ATSWide.read,ATSWide.marked,Bool.false_eq_true,if_false,ATSWide.meaning]
  rw [Game.reachUntil_unfold]
  simp only [Game.untilStep,not_or,Classical.not_not]

variable (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat)

def win (n : Nat) (s : Node p) :=
  truth (m:=m) (S:=Node p) (arena h f z).model l n s

theorem unfoldWin (n : Nat) (s : Node p) :
    win h f z l (n+1) s ↔ ((row h f s).labels[0] = true ∨ ((row h f s).labels[1] = true ∧
      control h f z l (fun t => ¬win h f z l n t) s)) ∨
      ((row h f s).labels[2] = true ∧ control h f z l (win h f z l (n+1)) s) :=
  unfoldTruth (m:=m) (S:=Node p) (arena h f z).model l n s

end ATL.Complexity.Implicit.Hard
