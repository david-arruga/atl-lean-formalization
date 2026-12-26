import ATL.Complexity.ATSVerifierFamilyProjection

/-! MC-011. A binary sequential verifier problem. The history is
split into a presence mask and the previous answers, both padded
with zeroes. This distinguishes a negative answer from a future
position. One fixed verifier sees the input, that history and the
new witness. No ATL or satisfaction predicate occurs in this source. -/
namespace ATL.Complexity.ATSSequential
open Encoding ATSVerifier
variable {p : Nat}

def present (r t : Fin p) := decide (t.val < r.val)
def earlier (a : Fin p → Bool) (r t : Fin p) :=
  if t.val < r.val then a t else false

def input (w : Word) (a : Fin p → Bool) (r : Fin p) (z : Word) :=
  prefixOf w ++ (List.ofFn (present r) ++ List.ofFn (earlier a r) ++ z)

def Consistent (V : Language) (w : Word) (k : Nat) (a : Fin p → Bool) :=
  ∀ r, a r = true ↔ ∃ z : Word, z.length = k ∧ V (input w a r z)

theorem input_eq {a b : Fin p → Bool} (w z : Word) (r : Fin p)
    (h : ∀ t : Fin p, t.val < r.val → a t = b t) :
    input w a r z = input w b r z := by
  have t : earlier a r = earlier b r := by
    funext j
    unfold earlier
    split
    · exact h j (by assumption)
    · rfl
  rw [input,input,t]

theorem unique {V : Language} {w : Word} {k : Nat} {a b : Fin p → Bool}
    (f : Consistent V w k a) (g : Consistent V w k b) : a = b := by
  have u : ∀ i, ∀ r : Fin p, r.val < i → a r = b r := by
    intro i
    induction i with
    | zero => intro r h; omega
    | succ i ih =>
      intro r hr
      have e : ∀ t : Fin p, t.val < r.val → a t = b t := fun t h => ih t (by omega)
      apply Bool.eq_iff_iff.mpr
      rw [f r,g r]
      simp only [input_eq w _ r e]
  exact funext fun r => u p r r.isLt

def Yes (V : Language) (w : Word) (k : Nat) (pos : 0 < p) :=
  ∃ a : Fin p → Bool, Consistent V w k a ∧ a ⟨p-1,by omega⟩ = true

theorem final_iff {V : Language} {w : Word} {k : Nat} (pos : 0 < p)
    {a : Fin p → Bool} (h : Consistent V w k a) :
    Yes V w k pos ↔ a ⟨p-1,by omega⟩ = true := by
  constructor
  · rintro ⟨b,v,e⟩
    rw [unique h v]
    exact e
  · exact fun e => ⟨a,h,e⟩

def projection (V : Language) (s k : Nat) : Language :=
  fun w => Yes V w ((w.length+2)^k) (p:=(w.length+2)^s) (Nat.pow_pos (by omega))

def Verifiable (L : Language) :=
  ∃ V s k, InP V ∧ ∀ w, L w ↔ projection V s k w

end ATL.Complexity.ATSSequential
