import ATL.Satisfiability.HintikkaBridge

/-! A genuine pending until. The root can loop or reach the target under
the same profile. The rank must reject the loop on the active turn. -/
namespace ATL.Hintikka.Tableau.ExtractionTests
open Form Minimality

def root (f : T) := f = u ∨ f = delay ∨ f = a ∨ f = neg (neg x) ∨ f = x
def stop (f : T) := f = u ∨ f = b
def rest (f : T) := f = top false ∨ f = a
def sink := finish false rest
def goal := finish false stop

theorem reach_root : SR false (· = u) root := by
  have n : HasNext root := ⟨all,u,.inl (by change root x; simp [root])⟩
  refine ⟨root,⟨fun _ h => .inl h,?_,?_⟩,?_⟩
  · constructor <;> simp only [root,u,delay,x,conj,a,b] <;> grind
  · intro E incl c sub
    have d : E u := incl _ rfl
    have h : E delay := (c.progress all a b d).resolve_left (by
      intro e
      have := sub _ e
      simp [root,u,delay,x,conj,a,b] at this)
    have k : E a ∧ E (neg (neg x)) := c.refute _ _ h
    rintro f (rfl|rfl|rfl|rfl|rfl)
    · exact d
    · exact h
    · exact k.1
    · exact k.2
    · exact c.double _ k.2
  · funext f
    simp [finish,n]

theorem reach_goal : SR false (· = u) goal := by
  refine ⟨stop,⟨fun _ h => .inl h,?_,?_⟩,rfl⟩
  · constructor <;> simp only [stop,u,a,b] <;> grind
  · intro E incl c sub
    have d : E u := incl _ rfl
    have h := (c.progress all a b d).resolve_right (by
      intro e
      have := sub _ e
      simp [stop,u,conj,b] at this)
    rintro f (rfl|rfl)
    · exact d
    · exact h

theorem reach_sink : SR false (· = top false) sink := by
  refine ⟨rest,⟨fun _ h => .inl h,?_,?_⟩,rfl⟩
  · constructor <;> simp only [rest,top,a] <;> grind
  · intro E incl c sub
    have d : E (top false) := incl _ rfl
    have h : E a := (c.imply a a d).resolve_left (by
      intro e
      have := sub _ e
      simp [rest,top,a] at this)
    rintro f (rfl|rfl)
    · exact d
    · exact h

theorem loop_or_hit (o : Order root) (v : o.Profile) :
    o.prestate false v = (· = u) := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp
    ((o.positive (all,u)).mpr (by change root x; simp [root]))
  have unique (j : o.Low) : o.pos.get j = (all,u) := by
    have h := o.low_mem j
    simp only [root,u,x,delay,conj,a,Order.owner,Order.goal] at h ⊢
    grind
  have single : ∀ j : o.Low, j = i := by
    intro j
    have ind (l : List (Request 1 Bool)) (nd : l.Nodup)
        (a b : Fin l.length) (eq : l.get a = l.get b) : a = b := by
      induction l with
      | nil => exact Fin.elim0 a
      | cons x t ih =>
        obtain ⟨p,q⟩ := List.nodup_cons.mp nd
        cases a using Fin.cases <;> cases b using Fin.cases
        · rfl
        · rename_i r
          change x = t.get r at eq
          exact (p (eq.symm ▸ (List.get_mem t r))).elim
        · rename_i r
          change t.get r = x at eq
          exact (p (eq ▸ (List.get_mem t r))).elim
        · exact congrArg Fin.succ (ih q _ _ eq)
    exact ind _ o.posDistinct j i ((unique j).trans e.symm)
  have no (q : o.High) : False := by
    have h := (o.high_mem q).1
    simp [root,u,delay,x,a,conj] at h
  have fire : o.fires v i := by
    intro z _
    have a := (v z).isLt
    unfold Order.width at a
    have b : o.negs.length = 0 := Nat.eq_zero_of_not_pos fun h => no ⟨0,h⟩
    exact congrArg Fin.val (single ⟨(v z).val,by omega⟩)
  have hit : o.bodies v u := .inl ⟨i,fire,by unfold Order.goal; rw [e]⟩
  funext f
  apply propext
  constructor
  · rintro ((⟨j,_,rfl⟩|⟨q,_⟩)|⟨k,_⟩)
    · unfold Order.goal
      rw [unique j]
    · exact (no q).elim
    · exact (k ⟨_,hit⟩).elim
  · rintro rfl
    exact .inl hit

theorem same_profile (o : Order root) (v : o.Profile) :
    SR false (o.prestate false v) root ∧ SR false (o.prestate false v) goal ∧
    ¬ root b ∧ goal b := by
  rw [loop_or_hit]
  exact ⟨reach_root,reach_goal,by simp [root,u,a,b,x,delay,conj],.inl (.inr rfl)⟩

theorem active_no_loop {S : Type} {k : Nat} {B : Board 1 Bool S} (R : B.Cycle k)
    (s : S) (i : Fin (k+1)) (h : B.label s = root) (e : R.task i = u)
    (v : B.V s) : (R.child (s,i) v).1 ≠ s := by
  have a : Board.pending (B.label s) u := by
    rw [h]
    exact ⟨.inl rfl,by simp [root,u,a,b,delay,x,conj]⟩
  have fire (o : Order root) (w : o.Profile) : ∃ j, o.pos.get j = (all,u) ∧ o.fires w j := by
    have d : o.prestate false w u := by rw [loop_or_hit]
    rcases d with (⟨j,g,b⟩|⟨q,_,b⟩)|⟨_,b⟩
    · have r := o.low_mem j
      simp only [root,u,x,delay,conj,Minimality.a,Order.owner,Order.goal] at r
      exact ⟨j,by unfold u Minimality.a; grind,g⟩
    · cases b
    · cases b
  have f : B.follows s v u := by
    change ∃ j, (B.order s).pos.get j = (all,u) ∧ (B.order s).fires v j
    have aux (D : Label 1 Bool) (eq : D = root) (o : Order D) (w : o.Profile) :
        ∃ j, o.pos.get j = (all,u) ∧ o.fires w j := by
      subst D
      exact fire o w
    exact aux _ h (B.order s) v
  have d : R.active (s,i) v := by
    change Board.pending (B.label s) (R.task i) ∧ B.follows s v (R.task i)
    rw [e]
    exact ⟨a,f⟩
  have r : R.rank (R.child (s,i) v).1 (R.task i) < R.rank s (R.task i) :=
    (R.select (s,i) v).choose_spec.2 d
  intro eq
  rw [eq] at r
  exact Nat.lt_irrefl _ r

#print axioms same_profile
#print axioms active_no_loop
#print axioms Live.extraction
#print axioms Live.no_open
end ATL.Hintikka.Tableau.ExtractionTests
