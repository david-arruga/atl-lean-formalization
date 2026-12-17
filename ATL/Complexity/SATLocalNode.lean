import ATL.Complexity.SATLocalCases

/-! The three source bits choose the appropriate test. The answer
covers the entire expansion of the current original occurrence. -/
namespace ATL.Complexity.SATLocalNode
open Encoding SATCanvas SATSite SATLocalRead SATLocalCases SATQueryLogic SATLocalBranch
open SATIntervals SATQueryTape

def d : Word := [false,true,false]
def g : Word := [true,false,false]
def u : Word := [true,false,true]
def n := SATVirtual.notTag

def machine := choose (tag n) neg (choose (tag d) disj
  (choose (tag g) always (choose (tag u) untilRule opposite)))

def dispatch (w : Word) : Proc :=
  if w == n then neg else if w == d then disj else if w == g then always
  else if w == u then untilRule else opposite

theorem decoded {k p : Nat} (f : InputFormula k p) :
    dispatch ((payload f).take 3) = program f := by cases f <;> rfl

variable (x : FormulaInput) (a : Ink)
local notation "B" => List.length (encodeFormula x)

def accepts (i : Nat) :=
  match inspect x.players x.atoms (encodeFormula x) i with
  | none => false
  | some f => checks x a f

theorem call (pos : 0 < x.players) (i : Nat) (m : Mark x i) :
    Tests machine i (home x a) (accepts x a i) (16*price B) := by
  obtain ⟨f,t⟩ := atMark m
  obtain ⟨r,e⟩ := t.2
  have v := SATLocalCases.run a pos t
  rw [← decoded] at v
  have eq : accepts x a i = checks x a f := by
    rw [accepts,inspect,e,readTree_putTree]; rfl
  rw [eq,show 16*price B = 2*price B+(2*price B+(2*price B+(2*price B+8*price B))) by omega]
  apply branch (header a t n rfl)
  by_cases a₁ : ((payload f).take 3 == n) = true
  · rw [if_pos a₁]
    rw [dispatch,if_pos a₁] at v
    exact v.raise (by omega)
  rw [if_neg a₁]
  rw [dispatch,if_neg a₁] at v
  apply branch (header a t d rfl)
  by_cases a₂ : ((payload f).take 3 == d) = true
  · rw [if_pos a₂]
    rw [if_pos a₂] at v
    exact v.raise (by omega)
  rw [if_neg a₂]
  rw [if_neg a₂] at v
  apply branch (header a t g rfl)
  by_cases a₃ : ((payload f).take 3 == g) = true
  · rw [if_pos a₃]
    rw [if_pos a₃] at v
    exact v.raise (by omega)
  rw [if_neg a₃]
  rw [if_neg a₃] at v
  exact branch (header a t u rfl) v

end ATL.Complexity.SATLocalNode
