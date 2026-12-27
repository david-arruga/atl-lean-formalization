import ATL.Complexity.ImplicitLanding

/-! A coalition move pins exactly the first l bits. All remaining bits and the challenge are free. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def force (h : p+p ≤ m) (l : Nat) (f : CNF.Form m) (r : Fin p) (T : Node p → Prop) :=
  ∃ x : Joint (menus m p), ∀ y, T ((program h f r).run (merge (Projection.first l (m+1)) x y))

def extend (x : Fin l → Bool) (m : Nat) (i : Fin m) :=
  if e : i.val < l then x ⟨i.val,e⟩ else false

theorem pins (x : Fin l → Bool) : Projection.fixed l x (extend x m) := by
  intro i e
  simp [extend,e]

theorem locked (h : p+p ≤ m) (b : l ≤ m) (f : CNF.Form m) (r : Fin p) (T : Node p → Prop) :
    force h l f r T ↔ ∃ x : Fin l → Bool, ∀ v, Projection.fixed l x v →
      ∀ t : Fin (p+1), T ((program h f r).run (move v t)) := by
  constructor
  · rintro ⟨x,g⟩
    refine ⟨fun i => bits x ⟨i.val,by omega⟩,fun v e t => ?_⟩
    have d := g (move v t)
    have u : mix l (bits x) v = v := by
      funext i
      by_cases a : i.val < l
      · rw [mix,if_pos a]
        exact (e i a).symm
      · simp [mix,a]
    rw [← onto x,join b,u] at d
    exact d
  · rintro ⟨x,g⟩
    refine ⟨move (extend x m) (Fin.last p),fun y => ?_⟩
    rw [← onto y,join b]
    exact g _ (fun i a => by simp [mix,extend,a]) _

structure Agrees (T : Node p → Prop) (a : Fin p → Bool) (r : Fin p) : Prop where
  win : T (yes p)
  lose : ¬T (no p)
  pos : ∀ i : Fin p, i.val < r.val → (T (root i) ↔ a i = true)
  negated : ∀ i : Fin p, i.val < r.val → (T (neg i) ↔ a i = false)

def history (h : p+p ≤ m) (a : Fin p → Bool) (r : Fin p) (v : Fin m → Bool) :=
  ∀ i, v (flag h i) = ATSSequential.present r i ∧ v (prior h i) = ATSSequential.earlier a r i

theorem signed {T : Node p → Prop} {a : Fin p → Bool} {r : Fin p} (d : Agrees T a r)
    (i : Fin p) (b : Bool) : T (target r i b) ↔ b = ATSSequential.earlier a r i := by
  by_cases e : i.val < r.val
  · cases b
    · simpa only [target,if_pos e,Bool.false_eq_true,if_false,ATSSequential.earlier] using (d.negated i e).trans eq_comm
    · simpa only [target,if_pos e,if_true,ATSSequential.earlier] using (d.pos i e).trans eq_comm
  · cases b <;> simp [target,e,ATSSequential.earlier,d.win,d.lose]

theorem criterion (h : p+p ≤ m) (f : CNF.Form m) {T : Node p → Prop}
    {a : Fin p → Bool} {r : Fin p} (d : Agrees T a r) (v : Fin m → Bool) :
    (∀ t : Fin (p+1), T ((program h f r).run (move v t))) ↔
      history h a r v ∧ ¬CNF.Holds f v := by
  have b (i : Fin p) : T (land h r i v) ↔
      v (flag h i) = ATSSequential.present r i ∧ v (prior h i) = ATSSequential.earlier a r i := by
    by_cases e : v (flag h i) = ATSSequential.present r i <;> simp [land,e,signed d,d.lose]
  have z : T (if Boolean.satisfy (Projection.reject f) v then yes p else no p) ↔ ¬CNF.Holds f v := by
    rw [← Projection.reject_iff]
    cases Boolean.satisfy (Projection.reject f) v <;> simp [d.win,d.lose]
  simp only [resolve]
  constructor
  · intro g
    exact ⟨fun i => (b i).mp (by simpa using g i.castSucc),z.mp (by simpa using g (Fin.last p))⟩
  · rintro ⟨u,w⟩ t
    split
    · exact (b _).mpr (u _)
    · exact z.mpr w

end ATL.Complexity.Implicit.Hard
