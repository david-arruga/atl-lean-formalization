import ATL.Complexity.ATSOracleDialogue

/-! MC-011 candidate. Replaying a fabricated transcript cannot
escape the original clock. B answers suffice to reach a halt or
timeout for every possible history when the budget is B. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a) (budget : Nat → Nat)
    {p : Nat} (w : Word) (a₀ : Fin p → Bool)

def cursor (i : Nat) := replay (controller T budget) w a₀ i

theorem drops (i : Nat) (q : Word) (f : Bool → Cursor n a)
    (e : (controller T budget).poll (cursor T budget w a₀ i) = .ask q f) :
    (cursor T budget w a₀ (i+1)).2 < (cursor T budget w a₀ i).2 := by
  change (advance _ (cursor T budget w a₀ i)
    (if h : i < p then a₀ ⟨i,h⟩ else false)).2 < _
  rw [advance,e]
  exact consumes T _ _ e _

theorem reserve (i : Nat) :
    (∃ b, (controller T budget).poll (cursor T budget w a₀ i) = .halt b) ∨
    i + (cursor T budget w a₀ i).2 ≤ budget w.length := by
  induction i with
  | zero =>
    right
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | succ i ih =>
    cases e : (controller T budget).poll (cursor T budget w a₀ i) with
    | halt b =>
      left
      have frozen : cursor T budget w a₀ (i+1) = cursor T budget w a₀ i := by
        change advance (controller T budget) (cursor T budget w a₀ i)
          (if h : i < p then a₀ ⟨i,h⟩ else false) = _
        rw [advance,e]
      exact ⟨b,by rw [frozen,e]⟩
    | ask q f =>
      right
      rcases ih with ⟨b,g⟩|l
      · rw [e] at g; contradiction
      · have := drops T budget w a₀ i q f e
        omega

theorem bounded (i : Nat) (h : budget w.length ≤ i) :
    ∃ b, (controller T budget).poll (cursor T budget w a₀ i) = .halt b := by
  rcases reserve T budget w a₀ i with r|l
  · exact r
  · cases e : (controller T budget).poll (cursor T budget w a₀ i) with
    | halt b => exact ⟨b,rfl⟩
    | ask q f =>
      have := drops T budget w a₀ i q f e
      omega

end ATL.Complexity.ATSOracleTape
