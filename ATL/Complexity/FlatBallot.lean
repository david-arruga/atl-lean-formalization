import ATL.Complexity.FlatGates

/-! One universal word requests simultaneous successes and one challenge. Grand failures are unconditional. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def ballot (y : Word) (i : Fin k) := ATSPromise.Guess.value y (i.val+1)

def base (w : Word) := w.length+1

def elect (k : Nat) (y u : Word) :=
  ∀ i : Fin k, member u i → ballot y i = u.length

def challenge (k : Nat) (w y u : Word) :=
  ATSPromise.Guess.value y 0 = u.length ∧ ∀ i : Fin k, ballot y i < base w → member u i

def obey (k p : Nat) (w x y z u : Word) :=
  modal u →
  (value p x u → elect k y u → value p z (body k u)) ∧
  (¬ value p x u → grand k p w u ∨ challenge k w y u → ¬ value p z (body k u))

def accept (k p : Nat) (w x y z : Word) :=
  checked k p w ∧ (∃ i : Fin k, named k p w i) ∧
  value p x w ∧ coherent k p w x ∧ coherent k p w z ∧ every k p w (obey k p w x y z)

theorem low {f : Tree k p} {u : Word} (h : u ∈ windows f []) : u.length < base (tree f) := by
  obtain ⟨a,e⟩ := suffixOf h
  simp [base,tree,e]; omega

theorem unique {f : Tree k p} {u v : Word} (h : u ∈ windows f []) (g : v ∈ windows f [])
    (e : u.length = v.length) : u = v := by
  have t := suffix_eq h
  rw [e,suffix_eq g] at t
  exact t.symm

theorem included {f : Tree k p} {u : Word} (h : u ∈ windows f []) (m : modal u)
    {i : Fin k} (a : member u i) : f.decode.support i := by
  apply (named_eq f [] i).mp
  intro b
  exact (allWindows _ f []).mp b u h (.inl m) a

end ATL.Complexity.FlatSAT
