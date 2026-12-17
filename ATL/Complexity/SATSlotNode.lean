import ATL.Complexity.SATSlotRead

/-! A guard machine sees the descriptor address and both restored
rows. Its contract applies only to active next requests. -/
namespace ATL.Complexity.SATSlotNode
open Encoding SATCanvas SATSite SATLocalRead SATSlotSite SATSlotLogic SATSlotRule
open SATChildView SATSlotRead SATQuerySweep

abbrev Programs := Bool → Bool → Test

def machine (A : Programs) (g : Bool) : Test :=
  let p := parent (here (kind g))
  let q := child (readBody g)
  implies (parent (enabled g)) (combine (· && ·)
    (combine (· || ·) (combine (fun b c => !(b && c)) (A g true) p) q)
    (combine (· || ·) (combine (fun b c => !(b && !c)) (A g false) p) (invert q)))

def price (b c : Nat) := 1+5*SATLocalRead.price b+2*c

variable (x : FormulaInput) (a b : Ink) (A : Programs) (G : Guards) (C : Nat)
local notation "s" => pairTape (home x a) (home x b)
local notation "B" => List.length (encodeFormula x)

def Implements := ∀ g i, active x i g = true → ∀ sign, Runs (A g sign) i s (G g i sign) C

theorem call (pos : 0 < x.players) (impl : Implements x a b A G C)
    (g : Bool) (i : Nat) (m : Mark x i) :
    Runs (machine A g) i s (check x (words x a) (words x b) G g i) (price B C) := by
  have eq (z : Ink) (w : Word) : decide (w ∈ words x z) = has x z w := by
    apply Bool.eq_iff_iff.mpr
    rw [has,SATRowScan.member,decide_eq_true_eq]
  rw [check,eq,eq,show price B C = 1+SATLocalRead.price B+
    (C+SATLocalRead.price B+SATLocalRead.price B+
      (C+SATLocalRead.price B+SATLocalRead.price B)) by unfold price; omega]
  apply SATSlotLogic.guard (left _ (detect x a i g m))
  intro h
  have p := left (home x b) (request x a i g pos h)
  have q := right (home x a) (result x b i g pos h)
  have u := ((impl g i h true).combine (fun y z => !(y && z)) p).combine (· || ·) q
  have v := ((impl g i h false).combine (fun y z => !(y && !z)) p).combine (· || ·) q.invert
  exact u.combine (· && ·) v

end ATL.Complexity.SATSlotNode
