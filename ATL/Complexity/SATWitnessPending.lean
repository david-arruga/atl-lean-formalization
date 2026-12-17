import ATL.Complexity.SATWitnessPort

/-! A typed pending row supplies a retained continuation and at least
one triggered direction. A single universal implication scan suffices. -/
namespace ATL.Complexity.SATWitnessPending
open Encoding TypeElimination Voting SATWitnessPort SATWitnessDirections SATSlotCoverage

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (p : SATSlotRule.Row x)
local notation "m" => List.length (slots x.tree)

theorem retained (sub : ∀ a ∈ p, a ∈ closure x.tree) (pending : e.pending p = true) :
    ∃ j : Index x, (slots x.tree)[j.val] = target x e := by
  have mem : target x e ∈ slots x.tree := by
    cases e with
    | reach c a b =>
      exact (mem_slots ..).mpr (sub _ (of_decide_eq_true pending).2)
    | escape c a =>
      exact (mem_slots_negative ..).mpr (sub _ (of_decide_eq_true pending))
  obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
  exact ⟨⟨i,lt⟩,h⟩

theorem triggered (j : Index x) (eq : (slots x.tree)[j.val] = target x e) :
    (selected x e).isEmpty = false := by
  rw [SATWitnessChildren.nonempty]
  have ex : ∃ v, v ∈ Eventuality.directions x.tree e := by
    cases e with
    | reach c a b =>
      exact ⟨fun _ => .inl j,(Eventuality.reach_direction ..).mpr ⟨j,eq,fun _ _ => rfl⟩⟩
    | escape c a =>
      have neg : ∃ v, negativeMatch (ownerOf x.tree) v j := by
        by_cases grand : ∀ a : Fin x.players, (ownerOf x.tree j)[a.val] = true
        · exact ⟨fun _ => .inl j,Or.inl grand⟩
        obtain ⟨a,h⟩ := Classical.not_forall.mp grand
        exact ⟨_,Or.inr (refutation_complete (ownerOf x.tree) j (fun _ => j) (by simpa using h))⟩
      obtain ⟨v,h⟩ := neg
      exact ⟨v,(Eventuality.escape_direction ..).mpr ⟨j,eq,h⟩⟩
  obtain ⟨v,h⟩ := ex
  cases t : Eventuality.directions x.tree e <;> simp_all

def all (f : List Nat → Bool) :=
  (List.finRange ((m+m+1)^x.players)).all fun i =>
    let ds := SATProfileStrip.code (m+m) x.players i.val
    !SATWitnessTrigger.hit x e ds || f ds

theorem filter (f : List Nat → Bool) : all x e f = (selected x e).all f := by
  apply Bool.eq_iff_iff.mpr
  simp [all,selected,List.all_eq_true]

end ATL.Complexity.SATWitnessPending
