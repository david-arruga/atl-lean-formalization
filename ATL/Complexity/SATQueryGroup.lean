import ATL.Complexity.SATQueryLogic

/-! Inspect one address, including empty cells and the end blank. -/
namespace ATL.Complexity.SATQueryGroup
open Encoding SATPins SATSite SATVirtual SATReadRows SATCanvas SATQueryTape SATQueryLogic
open SATQueryCell

def checker (k : Kind) :=
  seq (SATQueryCell.test k .plain) (seq (SATQueryCell.test k .negative)
    (seq (SATQueryCell.test k .step) (SATQueryCell.test k .negStep)))

def absent (x : FormulaInput) (a : Ink) (e : Entry) (j : Nat) :=
  decide (key x e ∉ (SATPacked.selected (output x) a j).map (key x))

variable {x : FormulaInput} {e : Entry} {p : Pins}
local notation "B" => List.length (encodeFormula x)

theorem spec (a : Ink) (j : Nat) :
    absent x a e j = (miss x a e j .plain && (miss x a e j .negative &&
      (miss x a e j .step && miss x a e j .negStep))) := by
  have aux (l : Kind) : miss x a e j l = true ↔
      (l ∈ SATPacked.active (output x) a j → key x ⟨j,l⟩ ≠ key x e) := by
    simp [miss]; grind
  apply Bool.eq_iff_iff.mpr
  simp only [absent,decide_eq_true_eq,Bool.and_eq_true,aux,SATPacked.selected,
    List.map_map,List.mem_map,Function.comp_apply,not_exists,not_and]
  constructor
  · exact fun h => ⟨h _,h _,h _,h _⟩
  · rintro ⟨a,b,c,d⟩ l
    cases l <;> assumption

theorem inspect (a : Ink) (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = some e.addr) (free : p .right = none) (j : Nat) :
    Tests (checker e.kind) j (stack x a p) (absent x a e j) (4*price B) := by
  have t (l : Kind) : Tests (SATQueryCell.test e.kind l) j (stack x a p)
      (miss x a e j l) (price B) := single a pos h left free j l
  rw [spec,show 4*price B = price B+(price B+(price B+price B)) by omega]
  exact (t .plain).seq ((t .negative).seq ((t .step).seq (t .negStep)))

theorem end_blank (a : Ink) : absent x a e B = true := by
  have no (l : Kind) : l ∉ SATPacked.active (output x) a B := by
    intro m
    obtain ⟨lt,le⟩ := SATLocate.bounds x B (SATPacked.legal x m).1
    omega
  simp [spec,miss,no]

end ATL.Complexity.SATQueryGroup
