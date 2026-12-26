import ATL.Complexity.ATSClauses

/-! Indexed conjunctive normal form. Both levels of lists may be
empty. A signed literal is true when the assignment agrees with its sign. -/
namespace ATL.Complexity.ATSClauses.CNF

abbrev Form (m : Nat) := List (List (Fin m × Bool))

def Holds {m : Nat} (f : Form m) (v : Fin m → Bool) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, v l.1 = l.2

def Sat {m : Nat} (f : Form m) := ∃ v, Holds f v

end ATL.Complexity.ATSClauses.CNF
