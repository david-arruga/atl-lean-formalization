import ATL.Complexity.SATQueryMotion

/-! Test absence by a left-to-right scan. A hit stops at the cell
containing the selected variant. Exhaustion stops at the end blank. -/
namespace ATL.Complexity.SATQuerySweep
open Encoding SATPins SATTracks SATCanvas SATVirtual SATQueryTape SATQueryCell
open SATQueryGroup SATQueryMotion SATQueryLogic DecisionLink DecisionSeq

def loop (k : Kind) : Proc := ⟨_,DecisionCycle.loop (checker k).2 next⟩
def search (k : Kind) : Proc := ⟨_,follow first (loop k).2⟩
def price (n : Nat) := 4*SATQueryCell.price n+3

variable {x : FormulaInput} {e : Entry} {p : Pins}
local notation "B" => List.length (encodeFormula x)

theorem scan (a : Ink) (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = some e.addr) (free : p .right = none) (n i : Nat) (len : i+n = B) :
    ∃ t ≤ (n+1)*price B, ∃ j : Nat, j ≤ B ∧ Call (loop e.kind).2 i (stack x a p) t
      ((List.range n).all fun r => absent x a e (i+r)) j (stack x a p) := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at len
    subst i
    obtain ⟨_,le,path⟩ := inspect a pos h left free B
    rw [end_blank] at path
    refine ⟨_,?_,B,Nat.le_refl _,DecisionCycle.done path (SATQueryMotion.done x a p)⟩
    simp [price]; omega
  | succ n ih =>
    obtain ⟨_,le,path⟩ := inspect a pos h left free i
    rw [List.range_succ_eq_map,List.all_cons,Nat.add_zero,List.all_map,
      Nat.succ_mul (n+1)]
    cases b : absent x a e i <;> rw [b] at path
    · exact ⟨_,by unfold price; omega,i,by omega,DecisionCycle.reject next path⟩
    obtain ⟨_,ht,j,hj,v⟩ := ih (i+1) (by omega)
    rw [Bool.true_and,show ((fun r => absent x a e (i+r)) ∘ Nat.succ) =
      (fun r => absent x a e (i+1+r)) by funext r; simp [Nat.add_assoc,Nat.add_comm 1]]
    refine ⟨_,?_,j,hj,DecisionCycle.again path (advance x a p i (by omega)) v⟩
    unfold price at ht ⊢
    omega

def words (x : FormulaInput) (a : Ink) :=
  ((List.range (encodeFormula x).length).flatMap (SATPacked.selected (SATReadRows.output x) a)).map (key x)

theorem absent_iff (a : Ink) :
    ((List.range B).all (absent x a e)) = !(SATRowScan.found (words x a) (key x e)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,SATRowScan.member]
  simp [words,List.all_eq_true,absent,List.mem_flatMap]
  grind

theorem call (a : Ink) (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = some e.addr) (free : p .right = none) :
    ∃ t ≤ B+6+(B+1)*price B, ∃ j : Nat, j ≤ B ∧
      Call (search e.kind).2 e.addr (stack x a p) t
        (!(SATRowScan.found (words x a) (key x e))) j (stack x a p) := by
  obtain ⟨lt,le⟩ := SATLocate.bounds x e.addr h.1
  obtain ⟨_,ht,j,hj,path⟩ := scan a pos h left free B 0 (Nat.zero_add _)
  simp only [Nat.zero_add] at path
  rw [← absent_iff]
  exact ⟨_,by omega,j,hj,pass (reset x a p e.addr (by omega)) path⟩

end ATL.Complexity.SATQuerySweep
