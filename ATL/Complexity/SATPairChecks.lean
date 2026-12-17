import ATL.Complexity.SATPairDecision

/-! The two obligations share the physical row. The second runs
only after successful one-step search. -/
namespace ATL.Complexity.SATPairChecks
open Encoding SATLive SATLiveChecks SATBankTape SATChildView TypeElimination
open DecisionLink DecisionSeq
variable {m n : Nat} (M : Machine m SATChildView.width) (N : Machine n SATChildView.width)
variable (x : FormulaInput) (v : Word)

def NextTest (cost : Nat) := ∀ u w i, Current x v u w i →
  let s := SATChildView.clean (atRow x w v u)
  ∃ t ≤ cost, Call M (-3) s t (SATLiveChecks.next x v i) (-3) s

def WitnessTest (cost : Nat) := ∀ u w i, Current x v u w i → SATLiveChecks.next x v i = true →
  let s := SATChildView.clean (atRow x w v u)
  ∃ t ≤ cost, ∃ b, Call N (-3) s t b (-3) s ∧ (b = true ↔ witnesses x v i)

theorem combine {c d : Nat} (one : NextTest M x v c) (many : WitnessTest N x v d) :
    SATPairRound.RowTest (follow M N) x v (c+d) := by
  intro u w i h
  obtain ⟨_,le,a⟩ := one _ _ _ h
  have eq : passes x.tree (rows x v) i = true ↔ SATLiveChecks.next x v i = true ∧
      witnesses x v i := passes_iff ..
  cases b : SATLiveChecks.next x v i <;> rw [b] at a eq
  · rw [show passes x.tree (rows x v) i = false by simp at eq; exact eq]
    exact ⟨_,by omega,fail N a⟩
  · obtain ⟨_,lt,y,p,ok⟩ := many _ _ _ h b
    rw [show passes x.tree (rows x v) i = y by
      apply Bool.eq_iff_iff.mpr; rw [eq,ok]; simp]
    exact ⟨_,Nat.add_le_add le lt,pass a p⟩

theorem sufficient (c d : Nat → Nat)
    (test : ∀ y : FormulaInput, 0 < y.players → ∀ u, SATBankLoop.Reachable y u →
      NextTest M y u (c (encodeFormula y).length) ∧ WitnessTest N y u (d (encodeFormula y).length))
    (a k : Nat) (h : ∀ b, c b + d b ≤ 2^(a*(b+2)^k)) : InEXPTIME SATInput.language := by
  apply SATPairDecision.sufficient (follow M N) (fun b => c b+d b) _ a k h
  intro y pos u reach
  obtain ⟨one,many⟩ := test y pos u reach
  exact combine M N y u one many

end ATL.Complexity.SATPairChecks
