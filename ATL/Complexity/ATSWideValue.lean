import ATL.Complexity.ATSWideMeaning

/-! A specification by region vectors for the enlarged language.
Each binary temporal gate starts with the right operand. -/
namespace ATL.Complexity.ATSWide
open Encoding ATSOracle
variable (s : Source) (ask : Ask s)

def value : Tree s.players.val s.atoms.val → Region s
  | .atom a => Vector.ofFn fun i => (s.rows i).labels[a.val]
  | .neg f => Vector.ofFn fun i => !(value f)[i.val]
  | .disj f g => Vector.ofFn fun i => (value f)[i.val] || (value g)[i.val]
  | .next c f => (rounds s ask c .step (value f) 1).out
  | .always c f => (rounds s ask c (.keep (value f)) (top s) s.states.val).out
  | .until c f g => (rounds s ask c (.reach (value f) (value g)) (value g) s.states.val).out
  | .release c f g => (ATSOracle.release s ask c (value f) (value g)).out

theorem sound (ok : s.Valid) (e : Exact s ok ask) (f : Tree s.players.val s.atoms.val) :
    InputFormula.members (value s ask f) = meaning (model s ok) f := by
  induction f with
  | atom a =>
    funext i
    simp only [value,meaning,InputFormula.members,Vector.getElem_ofFn,Fin.eta]
    rfl
  | neg f ih => simp only [value,meaning,read_not,ih]
  | disj f g ih jh => simp only [value,meaning,read_or,ih,jh]
  | next c f ih => simp only [value,meaning,step s ok ask e,ih]
  | always c f ih =>
    simp only [value,meaning,keep s ok ask e,ih]
    exact funext fun i => propext ((model s ok).safe_iff_layer _ _ i).symm
  | «until» c f g ih jh =>
    simp only [value,meaning,reach s ok ask e,ih,jh]
    exact funext fun i => propext ((model s ok).reachUntil_iff_layer _ _ _ i).symm
  | release c f g ih jh =>
    simp only [value,meaning,release_correct s ok ask e,ih,jh]

end ATL.Complexity.ATSWide
