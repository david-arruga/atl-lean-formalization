import ATL.Satisfiability.HintikkaCoverage

/-! A selected request may need more than truth at the next state.
Fuse all votes while respecting an arbitrary strengthened postcondition
at the active index. This argument does not depend on preprocessing. -/
namespace ATL.Hintikka.Tableau.Order
open Form Board
variable {n : Nat} {P S : Type} {D : Label n P} (o : Order D)
  (M : Model (Fin n) S P) (s : S) (p : P) (v : o.Profile)

theorem fuse_goals (Q : o.Low → S → Prop) (R : o.High → S → Prop)
    (low : ∀ i, M.cpre (o.owner i) (Q i) s)
    (high : ∀ q, M.dpre (o.challenged q) (R q) s) :
    ∃ j, (∀ i, o.fires v i → Q i (M.next s j)) ∧
         (∀ q, o.selects v q → R q (M.next s j)) := by
  let I := {i : o.Low // o.fires v i}
  let C (i : I) := o.owner i.val
  have dis (i k : I) (a) (b : C i a) (d : C k a) : i = k :=
    Subtype.ext (unique_owner i.property k.property b d)
  let m (i : I) := (low i.val).choose
  by_cases active : ∃ q, o.selects v q
  · obtain ⟨q,z⟩ := active
    obtain ⟨c,r⟩ := high q
    let u := M.liftMove _ s c
    obtain ⟨a,b⟩ := fuse_reply M.toGame s C dis m (o.challenged q)
      (fun i _ w => contained i.property z w) u
    refine ⟨(u a).val,fun i e => (low i).choose_spec _ (b ⟨i,e⟩),?_⟩
    intro k e
    have eq := unique_selected e z
    subst k
    change R q (M.projectMove _ s (M.liftMove _ s c) a).val
    rw [M.project_liftMove]
    exact r a
  · obtain ⟨j,b⟩ := fuse M.toGame s C dis m
    exact ⟨j,fun i e => (low i).choose_spec _ (b ⟨i,e⟩),
      fun q e => (active ⟨q,e⟩).elim⟩

theorem post (Q : o.Low → S → Prop) (R : o.High → S → Prop)
    (low : ∀ i, M.cpre (o.owner i) (fun t => extended M t (o.goal i) ∧ Q i t) s)
    (high : ∀ q, M.dpre (o.challenged q)
      (fun t => extended M t (neg (o.target q)) ∧ R q t) s) :
    ∃ j, Sub (o.prestate p v) (extended M (M.next s j)) ∧
      (∀ i, o.fires v i → Q i (M.next s j)) ∧
      (∀ q, o.selects v q → R q (M.next s j)) := by
  obtain ⟨j,a,b⟩ := o.fuse_goals M s v _ _ low high
  refine ⟨j,?_,fun i h => (a i h).2,fun q h => (b q h).2⟩
  rintro f ((⟨i,h,rfl⟩|⟨q,h,rfl⟩)|⟨_,rfl⟩)
  · exact (a i h).1
  · exact (b q h).1
  · rw [extended,top,core,M.satisfies_imp]
    exact id

variable {M s} (truth : Sub D (extended M s))
include truth

theorem low_default (i : o.Low) :
    M.cpre (o.owner i) (fun t => extended M t (o.goal i) ∧ True) s := by
  obtain ⟨m,h⟩ := (of_model M).next s _ _ (truth _ (o.low_mem i))
  exact ⟨m,fun j e => ⟨h j e,trivial⟩⟩

theorem high_default (q : o.High) :
    M.dpre (o.challenged q) (fun t => extended M t (neg (o.target q)) ∧ True) s := by
  obtain ⟨r,h⟩ := (of_model M).counter s _ _ (truth _ (o.high_mem q).1)
  exact ⟨M.projectMove _ s r,fun m => ⟨h m,trivial⟩⟩

theorem low_progress (i : o.Low) (fire : o.fires v i) (Y : S → Prop)
    (win : M.cpre (o.owner i) (fun t => extended M t (o.goal i) ∧ Y t) s) :
    ∃ j, Sub (o.prestate p v) (extended M (M.next s j)) ∧ Y (M.next s j) := by
  let Q := fun k t => k = i → Y t
  have low (k : o.Low) : M.cpre (o.owner k) (fun t => extended M t (o.goal k) ∧ Q k t) s := by
    by_cases h : k = i
    · subst k
      exact M.cpre_mono _ (fun _ a => ⟨a.1,fun _ => a.2⟩) win
    · exact M.cpre_mono _ (fun _ a => ⟨a.1,fun b => (h b).elim⟩) (o.low_default truth k)
  obtain ⟨j,b,g,_⟩ := o.post M s p v Q (fun _ _ => True) low (o.high_default truth)
  exact ⟨j,b,g i fire rfl⟩

theorem high_progress (q : o.High) (fire : o.selects v q) (Y : S → Prop)
    (win : M.dpre (o.challenged q) (fun t => extended M t (neg (o.target q)) ∧ Y t) s) :
    ∃ j, Sub (o.prestate p v) (extended M (M.next s j)) ∧ Y (M.next s j) := by
  let R := fun k t => k = q → Y t
  have high (k : o.High) : M.dpre (o.challenged k)
      (fun t => extended M t (neg (o.target k)) ∧ R k t) s := by
    by_cases h : k = q
    · subst k
      obtain ⟨c,r⟩ := win
      exact ⟨c,fun a => ⟨(r a).1,fun _ => (r a).2⟩⟩
    · obtain ⟨c,r⟩ := o.high_default truth k
      exact ⟨c,fun a => ⟨(r a).1,fun b => (h b).elim⟩⟩
  obtain ⟨j,b,_,g⟩ := o.post M s p v (fun _ _ => True) R (o.low_default truth) high
  exact ⟨j,b,g q fire rfl⟩

theorem grand_progress (Y : S → Prop) (win : M.dpre (fun _ => True) Y s) :
    ∃ j, Sub (o.prestate p v) (extended M (M.next s j)) ∧ Y (M.next s j) := by
  obtain ⟨j,h⟩ := o.next_model M s truth p v
  obtain ⟨r,b⟩ := win
  let m : M.CoalitionMove (fun _ => True) s := fun a _ => j a
  obtain ⟨k,c,d⟩ := (r m).property
  have eq : k = j := funext fun a => c a trivial
  subst k
  exact ⟨j,h,d.symm ▸ b m⟩

end ATL.Hintikka.Tableau.Order
