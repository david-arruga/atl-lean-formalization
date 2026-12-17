import ATL.Complexity.SATDirectionLocate

/-! Enter on the temporal constructor. The matching request is
located by content, with all child pins clear upon arrival. -/
namespace ATL.Complexity.SATDirectionSource
open Encoding SATCanvas SATSlotSite SATSlotCoverage SATRegisterTape SATRegisterAddress
open SATDirectionCompare SATPins DecisionLink DecisionSeq

def start := follow (liftPins (write .left true .stay))
  (follow SATRankReturn.rewind SATRegisterFind.travel)
def release := liftPins (follow (write .firstEnd true .stay)
  (follow (SATClear.erase .left) (SATClear.erase .firstEnd)))
def machine := follow start (follow SATDirectionLocate.search release)
def cost (n : Nat) := 6*n+26+SATDirectionLocate.cost n

variable (x : FormulaInput) (a b : Ink) (i : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "s" => tape x a b empty

theorem clear (l : Nat) (hi : i ≤ B) (hl : l ≤ B) :
    ∃ t ≤ 4*B+17, Call release l (tape x a b (pin i)) t true l s := by
  let r := update (pin i) .firstEnd (some l)
  have p := SATTrial.put x (pin i) .firstEnd l rfl
  have q := SATClear.remove x r .left l i hl rfl
  rw [show update r .left none = SATLocalRead.anchor l by funext k; cases k <;> rfl] at q
  have z := SATClear.remove x (SATLocalRead.anchor l) .firstEnd i l hi rfl
  rw [show update (SATLocalRead.anchor l) .firstEnd none = empty by funext k; cases k <;> rfl] at z
  exact ⟨_,by omega,lift_call x a b (pass p (pass q z))⟩

theorem call (pos : 0 < x.players) (valid : SATQueryCell.Valid x ⟨i,.step⟩)
    (j : Index x) (key : word x i true = request x j) :
    ∃ t ≤ cost B, ∃ l g, Address x j l g ∧ Call machine i s t true l s := by
  obtain ⟨lo,hi⟩ := SATLocate.bounds x i valid.1
  have p := lift_call x a b (SATTrial.put x empty .left i rfl)
  have q := SATChildQueries.parent (SATQueryTape.stack x b (pin i))
    (SATLocalSweep.restore x a i (by omega) (by omega))
  have travel : Call SATLocalSweep.travel (-3) (SATLocalRead.home x a) (B+4)
      true B (SATLocalRead.home x a) :=
    SATQueryTape.call x a (SATRoute.onData_call x empty empty (SATMarkSweep.travel x))
  have begin := pass p (pass q (SATChildQueries.parent _ travel))
  obtain ⟨_,ht,l,g,addr,path⟩ := SATDirectionLocate.run x a b i j pos valid key _ B
    (Nat.le_refl _) rfl (by rw [SATRankIndex.total]; exact j.isLt)
  have cap := Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.succ_le_succ (SATRegisterLoop.fits x B)))
  rw [Nat.succ_eq_add_one B] at cap
  obtain ⟨_,hu,z⟩ := clear x a b i l (by omega) (Nat.le_of_lt addr.inside)
  exact ⟨_,by unfold cost SATDirectionLocate.cost; omega,l,g,addr,pass begin (pass path z)⟩

end ATL.Complexity.SATDirectionSource
