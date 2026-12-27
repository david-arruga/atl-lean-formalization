import ATL.Complexity.ATSPromiseGuess

/-! Reject malformed guesses by regenerating the entire certificate
from its computed positions. This works even if a digit was missing
or the last delimiter had trailing data. -/
namespace ATL.Complexity.ATSPromise.Guess
open Encoding Listed.Certificate ATSRetained.Family
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {n : X → Nat} {w u : X → Word}

theorem eqTest (a : Emit C u) (b : Emit C w) : Test C (fun x => u x = w x) := by
  have t := Compare.prefixBit (v:=fun x => w x ++ u x) (w:=fun _ => [])
    (append a b) (by simpa only [List.append_nil] using append b a) (by simp [Nat.add_comm])
  apply ((Test.bit (equal (size a) (size b))).both (Test.bit t)).iff
  intro x
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨l,e⟩
    have d := congrArg (List.take (u x).length) e
    rw [List.take_left,l,List.take_left] at d
    exact d
  · intro e; simp [e]

def positions (k : Nat) (z : Word) (i : Fin k) := value z i.val

theorem digits (xs : List Nat) : bits xs = xs.flatMap (fun n => unary n ++ [false]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [bits,ih,List.flatMap_cons,List.append_assoc]; rfl

theorem wellformed (a : Num C n) (b : Emit C w) :
    Test C (fun x => w x = bits (pack (positions (n x) (w x)))) := by
  apply eqTest b
  simp only [digits,pack,List.flatMap_map]
  apply enumerate a (f:=fun x i => unary (value (w x) i.val) ++ [false])
  exact append (read (lift a b) (index a)) (fixed _ [false])

theorem valid {k p q : Nat} (r : Listed.Row k p q) (c : Fin k → Bool)
    (u : Fin q → Bool) (z : Word) :
    (Listed.Certificate.check r c u z).out = true ↔ z = bits (pack (positions k z)) ∧
      (verify r c u (positions k z)).out = true := by
  rw [check_iff]
  constructor
  · rintro ⟨f,rfl,d⟩
    have e : positions k (bits (pack f)) = f := funext (invert f)
    rw [e]
    exact ⟨rfl,d⟩
  · exact fun h => ⟨_,h⟩

end ATL.Complexity.ATSPromise.Guess
