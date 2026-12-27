import ATL.Satisfiability.FlatConditions

/-! A canonical game stores the last profile and labels it by the fixed outer witness and the players’ choices. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
def game (k : Nat) (x : Fin n → Prop) : Model (Fin k) (Fin k → Prop) (Fin (n+k)) where
  Action _ _ := Prop
  actionNonempty _ _ := ⟨False⟩
  next _ j := j
  label j := valuation x j

theorem outerValue (x : Fin n → Prop) (z : Fin k → Prop) (i : Fin n) :
    valuation x z (i.castAdd k) = x i := by simp [valuation]

theorem innerValue (x : Fin n → Prop) (z : Fin k → Prop) (i : Fin k) :
    valuation x z (Fin.natAdd n i) = z i := by
  simp [valuation,Nat.not_lt.mpr (Nat.le_add_right n i.val)]

theorem controls (x : Fin n → Prop) (s : Fin k → Prop) (i : Fin k) :
    (game k x).Satisfies (own n i) s := by
  rw [own,Model.satisfies_conj,Model.satisfies_next_iff_cpre,Model.satisfies_next_iff_cpre]
  constructor
  · refine ⟨fun _ _ => True,fun j g => ?_⟩
    change valuation x j (Fin.natAdd n i)
    erw [innerValue x j i]
    exact (show (j i : Prop) = True from g i rfl).mpr trivial
  · refine ⟨fun _ _ => False,fun j g => ?_⟩
    change ¬valuation x j (Fin.natAdd n i)
    erw [innerValue x j i]
    exact (show (j i : Prop) = False from g i rfl).mp

theorem realize (pos : 0 < k) {U : Fin k → Prop} {B : Form n k} (b : propOnly B)
    (h : sentence U B) : (reduce U B).TightSatisfiable := by
  classical
  obtain ⟨x,g⟩ := h
  let s := fun _ : Fin k => False
  apply (tight pos U B).mpr
  apply finiteSatisfiable_of_satisfies pos B.baseAtom (game k x) (s:=s)
  rw [conditions]
  refine ⟨fun i => (outerSat _ _ i).mpr ?_,controls x s,fun m => ?_⟩
  · by_cases e : x i
    · exact Or.inl fun j => (outerValue x j i).mpr e
    · exact Or.inr fun j h => e ((outerValue x j i).mp h)
  · let y : Fin k → Prop := fun i => if a : U i then m i a else False
    obtain ⟨z,t,u⟩ := g y
    refine ⟨z,fun i a => ?_,(propositional _ _ B b).mpr u⟩
    exact (propext (t i a)).trans (dif_pos a)

end ATL.Flat
