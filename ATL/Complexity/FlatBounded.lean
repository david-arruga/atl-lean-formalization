import ATL.Complexity.FlatObjective

/-! Constant continuation makes all four tests finite. The witness is inspected before the guard requirement. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

theorem short_iff (d : 2 ≤ N) (P Q : Nat → Prop) :
    shortBefore N P Q ↔ before (P ∘ clip N) (Q ∘ clip N) := by
  constructor
  · rintro ⟨i,q,a⟩
    refine ⟨i.val,?_,fun j h => ?_⟩
    · simpa [clip,Nat.min_eq_left (show i.val ≤ N-1 by omega)] using q
    · simpa [clip,Nat.min_eq_left (show j ≤ N-1 by omega)] using a ⟨j,by omega⟩ h
  · rintro ⟨i,q,a⟩
    refine ⟨⟨clip N i,by unfold clip; omega⟩,q,fun j h => ?_⟩
    change j.val < min i (N-1) at h
    simpa [clip,Nat.min_eq_left (show j.val ≤ N-1 by omega)] using a j.val (by omega)

theorem finiteWatch (d : 2 ≤ N) (D : Kind) (P Q : Nat → Prop) :
    short D N P Q ↔ watch D (P ∘ clip N) (Q ∘ clip N) := by
  cases D with
  | step => simp [watch,short,clip,Nat.min_eq_left (show 1 ≤ N-1 by omega)]
  | globally => exact not_congr (short_iff d (fun _ => True) (fun i => ¬P i))
  | reach => exact short_iff d P Q
  | release => exact not_congr (short_iff d (fun i => ¬P i) (fun i => ¬Q i))

theorem sampleAll (ws : List Word) (h : ws.length+2 ≤ N)
    (D : Word → Kind) (P Q : Word → Nat → Prop) :
    ∃ t, fixed N t ∧ t 0 = 0 ∧ ∀ u ∈ ws,
      (watch (D u) (P u ∘ t) (Q u ∘ t) ↔ watch (D u) (P u) (Q u)) := by
  let a := fun u => retain (D u) (P u) (Q u)
  let c := fun u => (a u).choose
  obtain ⟨t,m,g,e,v,d⟩ := schedule (ws.map c) (by simpa using h)
  exact ⟨t,g,e,fun u b => (a u).choose_spec t m v (d _ (List.mem_map.mpr ⟨u,b,rfl⟩))⟩

theorem count (f : Tree k p) (r : Word) : (windows f r).length = f.decode.nodeCount := by
  induction f generalizing r <;>
    simp [InputFormula.decode,Formula.nodeCount,windows, *] <;> omega

end ATL.Complexity.FlatSAT.Temporal
