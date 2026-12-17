import ATL.Complexity.SATMatrixLogic

/-! A guard machine sees the descriptor address and both restored
rows. Its contract applies only to active next requests. -/
namespace ATL.Complexity.SATMatrixNode
open Encoding SATCanvas SATSite SATLocalRead SATSlotSite SATMatrixLogic SATSlotRule
open SATMatrixTape SATChildView SATSlotRead SATQuerySweep

abbrev Programs := Bool → Bool → Test

def machine (A : Programs) (g : Bool) : Test :=
  let p := onRows (SATSlotLogic.parent (here (kind g)))
  let q := onRows (SATSlotLogic.child (readBody g))
  implies (onRows (SATSlotLogic.parent (enabled g))) (combine (· && ·)
    (combine (· || ·) (combine (fun b c => !(b && c)) (A g true) p) q)
    (combine (· || ·) (combine (fun b c => !(b && !c)) (A g false) p) (invert q)))

def price (b c : Nat) := 1+5*SATLocalRead.price b+2*c

variable (r : Saved) (x : FormulaInput) (a b : Ink) (A : Programs) (G : Guards) (C : Nat)
local notation "s" => SATMatrixTape.board r (pairTape (home x a) (home x b))
local notation "B" => List.length (encodeFormula x)

def Implements := ∀ g i, active x i g = true → ∀ sign, Runs (A g sign) i s (G g i sign) C

theorem call (pos : 0 < x.players) (impl : Implements r x a b A G C)
    (g : Bool) (i : Nat) (m : Mark x i) :
    Runs (machine A g) i s (check x (words x a) (words x b) G g i) (price B C) := by
  have eq (z : Ink) (w : Word) : decide (w ∈ words x z) = has x z w := by
    apply Bool.eq_iff_iff.mpr
    rw [has,SATRowScan.member,decide_eq_true_eq]
  rw [check,eq,eq,show price B C = 1+SATLocalRead.price B+
    (C+SATLocalRead.price B+SATLocalRead.price B+
      (C+SATLocalRead.price B+SATLocalRead.price B)) by unfold price; omega]
  apply SATMatrixLogic.guard (rows r (SATSlotLogic.left _ (detect x a i g m)))
  intro h
  have p := rows r (SATSlotLogic.left (home x b) (request x a i g pos h))
  have q := rows r (SATSlotLogic.right (home x a) (result x b i g pos h))
  have u := ((impl g i h true).combine (fun y z => !(y && z)) p).combine (· || ·) q
  have v := ((impl g i h false).combine (fun y z => !(y && !z)) p).combine (· || ·) q.invert
  exact u.combine (· && ·) v

end ATL.Complexity.SATMatrixNode
