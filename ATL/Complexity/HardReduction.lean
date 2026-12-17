import ATL.Complexity.HardComplete

/-! Semantic translation at an exponential deadline. The cost of
printing the formula in a binary representation is a separate obligation. -/
namespace ATL.Complexity.HardReduction
open HardNames HardRules Circular
variable {n a : Nat} (M : Machine n a)

theorem correct (d : Nat) (w : List Bool) (hw : w.length ≤ horizon d) :
    CTL.FiniteSatisfiable (formula M (names n a d) d w) ↔
      (M.circle (horizon d) w).Reports M (horizon d) true := by
  constructor
  · rintro ⟨q,edge,label,serial,s,h⟩
    exact HardSound.report M _ d w (S := Fin q) ⟨edge,label,serial⟩ hw s h
  · exact HardComplete.model M d w hw

def encode (w : List Bool) (e : Nat) :=
  formula M (names n a (e+w.length+2)) (e+w.length+2) w

theorem transfer {T : Nat → Nat} {L : Language} (h : M.DecidesWithin L T)
    (w : List Bool) (e : Nat) (bound : T w.length ≤ 2^e) :
    CTL.FiniteSatisfiable (encode M w e) ↔ L w := by
  have := exponential_spec w.length e
  exact (correct M (e+w.length+2) w (by omega)).trans (h.exponential_reports w e bound).1

theorem semantic {L : Language} (h : InEXPTIME L) :
    ∃ k n a : Nat, ∃ D : Machine n a, ∀ w : List Bool,
      CTL.FiniteSatisfiable (encode D w ((w.length+2)^k)) ↔ L w := by
  obtain ⟨k,n,a,D,hd⟩ := h
  exact ⟨k,n,a,D,fun w => transfer D hd w _ (Nat.le_refl _)⟩

end ATL.Complexity.HardReduction
