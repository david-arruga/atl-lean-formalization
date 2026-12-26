import ATL.Satisfiability.HintikkaProgress

/-! A sufficient semantic condition for E3 survival. It is not assumed
of arbitrary original inputs. Only the labels true somewhere in the
chosen model and reachable with the chosen orders need to be retained. -/
namespace ATL.Hintikka.Tableau.Orders
open Form Board
variable {n : Nat} {P S : Type} {p : P} {f : F n P}
  (O : Orders f p) (M : Model (Fin n) S P)

def region : PoolOf f p := fun s => O.Initial s ∧ ∃ x, Sub s.val (extended M x)

def Responsive := ∀ s, O.Initial s → ∀ x, Sub s.val (extended M x) →
  ∀ e : Event n P, s.val e.formula → extended M x e.target → s.val e.target

def service (e : Event n P) (x : S) :=
  ∀ s, O.Initial s → Sub s.val (extended M x) → s.val e.formula →
    O.marks (O.region M) e (capacity f) s

theorem region_stable : O.Stable (O.region M) := by
  constructor
  · rintro s ⟨i,x,h⟩
    exact ⟨i,(local_survival s.property M x h).1⟩
  · rintro s ⟨i,x,h⟩ v
    obtain ⟨c,b⟩ := local_survival s.property M x h
    obtain ⟨E,j,d,g,a⟩ := b (O s) v
    exact ⟨⟨E,g⟩,⟨.step i c v d,_,a⟩,d⟩

theorem region_child (s : Node f p) (i : O.Initial s) (x : S) (h : Sub s.val (extended M x))
    (v : (O s).Profile) (y : S) (d : Sub ((O s).prestate p v) (extended M y)) :
    ∃ t, O.Initial t ∧ Sub t.val (extended M y) ∧ O.arrow s v t := by
  have c := (local_survival s.property M x h).1
  obtain ⟨E,a,u⟩ := sr_sub_model (f := f) p M y
    ((O s).pre_bound (enough f p) (bounded s.property) (serial_allowed f p) v) d
  exact ⟨⟨E,.step s.property c (O s) v a⟩,.step i c v a,u,a⟩

theorem region_hit (e : Event n P) (s : Node f p) (a : O.region M s) (b : s.val e.target) :
    O.marks (O.region M) e (capacity f) s :=
  (O.mark_bound _ _ _).mp ⟨0,a,b⟩

theorem service_hit (r : O.Responsive M) (e : Event n P) (x : S)
    (b : extended M x e.target) : O.service M e x :=
  fun s i h d => O.region_hit M e s ⟨i,x,h⟩ (r s i x h e d b)

theorem service_step (e : Event n P) (x : S)
    (advance : ∀ s : Node f p, Sub s.val (extended M x) → ∀ v, e.fires (O s) v →
      ∃ j, Sub ((O s).prestate p v) (extended M (M.next x j)) ∧ O.service M e (M.next x j)) :
    O.service M e x := by
  let H := O.region_stable M
  intro s i h d
  have a : O.region M s := ⟨i,x,h⟩
  by_cases b : s.val e.target
  · exact O.region_hit M e s a b
  have u : pending (H.live.board.label (H.vertex s a)) e.formula :=
    (e.pending _).mpr ⟨d,b⟩
  rw [O.terminal_marks]
  refine Or.inr ⟨a,fun v w => ?_⟩
  obtain ⟨j,y,k⟩ := advance s h v w
  obtain ⟨t,z,g,l⟩ := O.region_child M s i x h v _ y
  have keep : O.region M t := ⟨z,_,g⟩
  have carry : t.val e.formula :=
    H.live.board.carry e (s := H.vertex s a) (t := H.vertex t keep) (v := v) u w l
  exact ⟨t,keep,l,k t z g carry⟩

theorem region_root (x : S) (h : extended M x f) :
    ∃ s, O.region M s ∧ s.val f := by
  obtain ⟨D,a,b⟩ := sr_model p M x [f] (by
    intro g m
    have e : g = f := by simpa using m
    exact e.symm ▸ h)
  have z : SR p (· = f) D := by simpa using a
  exact ⟨⟨D,.initial z⟩,⟨.root z,x,b⟩,sr_contains z _ rfl⟩

end ATL.Hintikka.Tableau.Orders
