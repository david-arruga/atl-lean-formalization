import ATL.Satisfiability.HintikkaReorder
import ATL.Satisfiability.HintikkaDeletion

/-! Initial reachability, markings and final labels are independent
of both the local order of requests and the global order of tests. -/
namespace ATL.Hintikka.Tableau.Orders
open Board
variable {n : Nat} {P : Type} {f : F n P} {p : P} (O R : Orders f p)

theorem initial_sub (s : Node f p) (a : O.Initial s) : R.Initial s := by
  induction a with
  | root h => exact .root h
  | @step u t _ c v d ih =>
    obtain ⟨w,h⟩ := (O u).remap (R u) v
    exact .step ih c w (by unfold arrow at *; rw [← h.pre]; exact d)

theorem initial_eq : O.Initial = R.Initial :=
  funext fun s => propext ⟨O.initial_sub R s,R.initial_sub O s⟩

theorem first_eq : O.first = R.first := by
  unfold first
  rw [O.initial_eq R]

theorem total_imp (A : PoolOf f p) (s : Node f p) (h : O.total A s) : R.total A s := by
  intro v
  obtain ⟨w,g⟩ := (R s).remap (O s) v
  obtain ⟨t,a,d⟩ := h w
  exact ⟨t,a,by unfold arrow at *; rw [g.pre]; exact d⟩

theorem marks_imp (A : PoolOf f p) (e : Event n P) (k : Nat) (s : Node f p)
    (h : O.marks A e k s) : R.marks A e k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with m|⟨a,m⟩
    · exact Or.inl (ih s m)
    refine Or.inr ⟨a,fun v b => ?_⟩
    obtain ⟨w,g⟩ := (R s).remap (O s) v
    obtain ⟨t,u,d,y⟩ := m w (g.event_imp e b)
    exact ⟨t,u,by unfold arrow at *; rw [g.pre]; exact d,ih t y⟩

theorem change_order {A : PoolOf f p} (h : O.SoundSet A) : R.SoundSet A :=
  ⟨⟨fun s a => by rw [R.first_eq O]; exact h.initial s a,
    fun s a => O.total_imp R A s (h.serial s a)⟩,
    fun e s a d => O.marks_imp R A e _ s (h.marked e s a d)⟩

variable {O R} {l r : List (Event n P)}

theorem final_eq (a : O.Agenda l) (b : R.Agenda r) : O.final l = R.final r :=
  funext fun s => propext ⟨(O.change_order R (final_sound a)).greatest r s,
    (R.change_order O (final_sound b)).greatest l s⟩

theorem open_iff (a : O.Agenda l) (b : R.Agenda r) : O.IsOpen l ↔ R.IsOpen r := by
  unfold IsOpen
  rw [final_eq a b]

end ATL.Hintikka.Tableau.Orders
