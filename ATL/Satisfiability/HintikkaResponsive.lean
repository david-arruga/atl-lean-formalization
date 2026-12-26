import ATL.Satisfiability.HintikkaRegion

/-! Lift semantic least fixed points to terminal marks. Use a conjunction
with truth to ensure that the strengthened response still discharges
the selected ordinary next requirement. No finite model is assumed. -/
namespace ATL.Hintikka.Tableau.Orders
open Form Board
variable {n : Nat} {P S : Type} {p : P} {f : F n P}
  (O : Orders f p) (M : Model (Fin n) S P) (r : O.Responsive M)
include r

theorem reach_service (C : Fin n → Prop) (a b : F n P) (x : S)
    (win : extended M x («until» C a b)) : O.service M (.reach C a b) x := by
  let e := Event.reach C a b
  let W := fun y => extended M y e.formula
  let Y := fun y => W y ∧ O.service M e y
  suffices Y x from this.2
  apply M.reachUntil_induction C (M.Satisfies (core a)) (M.Satisfies (core b)) Y _ win
  intro y h
  rcases h with hit|⟨guard,step⟩
  · exact ⟨(extended_until M y C a b).mpr (.inl hit),O.service_hit M r e y hit⟩
  · have truth : W y := (extended_until M y C a b).mpr
      (.inr ⟨guard,(M.satisfies_next_iff_cpre C _ y).mpr
        (M.cpre_mono C (fun _ z => z.1) step)⟩)
    refine ⟨truth,O.service_step M e y ?_⟩
    rintro s d v ⟨i,k,g⟩
    apply (O s).low_progress p v d i g
    unfold Order.owner Order.goal
    rw [k]
    exact step

theorem fail_service (C : Fin n → Prop) (a : F n P) (x : S)
    (win : extended M x (neg (always C a))) : O.service M (.fail C a) x := by
  let e := Event.fail C a
  let W := fun y => extended M y e.formula
  let Y := fun y => W y ∧ O.service M e y
  obtain ⟨eq,ind⟩ := M.not_safe_least C (M.Satisfies (core a))
  suffices Y x from this.2
  apply ind Y _ x win
  intro y h
  rcases h with hit|step
  · exact ⟨(eq y).mpr (.inl hit),O.service_hit M r e y hit⟩
  · have truth : W y := by
      obtain ⟨c,m⟩ := step
      exact (eq y).mpr (.inr ⟨c,fun a => (m a).1⟩)
    refine ⟨truth,O.service_step M e y ?_⟩
    rintro s d v (grand|⟨q,k,g⟩)
    · have h : M.dpre (fun _ => True) Y y := grand ▸ step
      obtain ⟨j,u,b⟩ := (O s).grand_progress p v d Y h
      exact ⟨j,u,b.2⟩
    · apply (O s).high_progress p v d q g
      unfold Order.challenged Order.target
      rw [k]
      exact step

theorem region_sound : O.SoundSet (O.region M) := by
  refine ⟨O.region_stable M,?_⟩
  rintro e s ⟨i,x,h⟩ d
  cases e with
  | reach C a b => exact O.reach_service M r C a b x (h _ d) s i h d
  | fail C a => exact O.fail_service M r C a x (h _ d) s i h d

theorem responsive_open (l : List (Event n P)) (x : S) (h : extended M x f) :
    O.IsOpen l := by
  obtain ⟨s,a,b⟩ := O.region_root M x h
  exact ⟨s,(O.region_sound M r).greatest l s a,b⟩

end ATL.Hintikka.Tableau.Orders
