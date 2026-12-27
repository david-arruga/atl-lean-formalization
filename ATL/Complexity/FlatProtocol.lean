import ATL.Complexity.FlatRibbon

/-! The successor block contains a polynomial path certificate. All rows use the same local gates as the X verifier. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

def readAt (p N : Nat) (z u : Word) (i : Nat) := value p (row N z i) u

def inspect (k p N : Nat) (z u : Word) :=
  short (kind R k u) N (readAt p N z (body k u)) (readAt p N z (rhs k p u))

def obey (k p N : Nat) (w x y z u : Word) :=
  maskTag u →
  (value p x u → elect k y u → inspect R k p N z u) ∧
  (¬ value p x u → grand k p w u ∨ challenge k w y u → ¬ inspect R k p N z u)

def accept (k p N : Nat) (w x y z : Word) :=
  every k p w (syntaxOK R k p) ∧ (∃ i : Fin k, named k p w i) ∧
  value p x w ∧ row N z 0 = x ∧
  (∀ i : Fin N, coherent k p w (row N z i.val)) ∧ every k p w (obey R k p N w x y z)

def condition (k p : Nat) (w : Word) (N : Nat) :=
  ∃ x : Word, x.length = N ∧ ∀ y : Word, y.length = N^3 →
    ∃ z : Word, z.length = N^2 ∧ accept R k p N w x y z

theorem unary {u : Word} (h : maskTag u) (b : ¬ binary u) :
    kind R k u = .step ∨ kind R k u = .globally := by
  unfold kind
  rcases h with a|a|a
  · exact .inl (if_pos a)
  · by_cases d : modal u
    · exact .inl (if_pos d)
    · exact .inr (by rw [if_neg d,if_pos (show unaryG u from a)])
  · exact (b a).elim

theorem respect {u : Word} (h : maskTag u) {P Q L J : Nat → Prop}
    (l : ∀ i, P i ↔ L i) (q : binary u → ∀ i, Q i ↔ J i) :
    watch (kind R k u) P Q ↔ watch (kind R k u) L J := by
  rw [show P = L from funext fun i => propext (l i)]
  by_cases b : binary u
  · rw [show Q = J from funext fun i => propext (q b i)]
  · rcases unary R (k:=k) h b with a|a <;> rw [a] <;> rfl

end ATL.Complexity.FlatSAT.Temporal
