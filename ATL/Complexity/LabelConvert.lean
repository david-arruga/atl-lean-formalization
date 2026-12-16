import ATL.Complexity.LabelPack
import ATL.Complexity.MenuClock

/-! Conversion from a nested source with an exact first halt, including empty rows. -/
namespace ATL.Complexity.LabelConvert
open WordPath LabelPack LabelPackRow
open IndexMemory (Bank)
variable {q p : Nat} (v : Vector (Vector Bool p) q) (old : Bank)
local notation "A" => machine v
local notation "B" => limit q p

def cost (q p : Nat) := q*(5*p+3)+1

theorem rows (n : Nat) (hn : n ≤ q) :
    Path A (B) (.load 0 0 old) (n*(5*p+3)) (.load n (n*p) (written v old (n*p))) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,show written v old 0 = old by funext j; simp [written]]
    exact .refl _
  | succ n ih =>
    rw [Nat.succ_mul]
    exact join (ih (by omega)) (single v old ⟨n,hn⟩)

theorem path :
    Path A (B) (.load 0 0 old) (cost q p) (.done (q*p) (LabelBank.view v old)) := by
  have a := rows v old q (Nat.le_refl _)
  have w : written v old (q*p) = LabelBank.view v old := by
    funext j
    by_cases h : j < q*p
    · simp [written,h]
    · simp [written,h,LabelBank.outside v old j (by omega)]
  rw [w] at a
  refine join a (.step rfl ⟨Nat.le_refl _,by unfold limit; omega,by unfold limit; omega,
    by unfold limit; omega⟩ ?_)
  simp only [machine,tick,dif_neg (Nat.lt_irrefl _)]
  exact .refl _

def run : Bank :=
  match execute A (cost q p) (.load 0 0 old) with
  | .done _ b => b
  | _ => old

theorem exactTime : MenuClock.First A (.load 0 0 old) (cost q p) :=
  MenuClock.of_path (path v old) rfl

theorem result : run v old = LabelBank.view v old := by
  rw [run,stops (path v old) rfl (Nat.le_refl _)]

theorem correct : LabelBank.Holds v (run v old) ∧ ∀ j, q*p ≤ j → run v old j = old j := by
  rw [result]
  exact ⟨LabelBank.viewed v old,LabelBank.outside v old⟩

end ATL.Complexity.LabelConvert
