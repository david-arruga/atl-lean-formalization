import ATL.Satisfiability.HintikkaFiniteRun

/-! A one-state grand negative loop. There is no high index.
A test quantifying only over selected high indices would mark it.
The all-profile test never does. -/
namespace ATL.Hintikka.Tableau.TerminalTests
open Form Minimality

def e : Event 1 Bool := .fail all a
def g := always all a
def back := neg (next all g)
def dual := next empty (neg g)
def here (f : T) := f = neg g ∨ f = back ∨ f = dual

theorem reach : SR false (· = neg g) here := by
  have n : HasNext here := ⟨empty,neg g,.inl (.inr (.inr rfl))⟩
  refine ⟨here,⟨fun _ h => .inl h,?_,?_⟩,?_⟩
  · constructor <;> simp only [here,g,back,dual,a] <;> try grind
    intro f h
    simp at h
    rw [h.2]
    exact .inr (.inr rfl)
  · intro E incl c sub
    have d : E (neg g) := incl _ rfl
    have b : E back := (c.fail all a d).resolve_left (by
      intro y
      have := sub _ y
      simp [here,g,back,dual,a] at this)
    rintro f (rfl|rfl|rfl)
    · exact d
    · exact b
    · exact c.grand _ b
  · funext f
    simp [finish,n]

theorem loop_pre (o : Order here) (v : o.Profile) : o.prestate false v = (· = neg g) := by
  obtain ⟨i,d⟩ := List.mem_iff_get.mp
    ((o.positive (empty,neg g)).mpr (.inr (.inr rfl)))
  have fire : o.fires v i := by
    intro x h
    unfold Order.owner at h
    rw [d] at h
    exact False.elim h
  have b : o.bodies v (neg g) :=
    .inl ⟨i,fire,by unfold Order.goal; rw [d]⟩
  funext f
  apply propext
  constructor
  · rintro ((⟨j,_,rfl⟩|⟨q,_,rfl⟩)|⟨k,_⟩)
    · have h := o.low_mem j
      simp only [here,dual,g,back] at h ⊢
      grind
    · obtain ⟨h,x,y⟩ := o.high_mem q
      simp [here,dual,g,back] at h
      rw [h.1] at y
      exact (y trivial).elim
    · exact (k ⟨_,b⟩).elim
  · rintro rfl
    exact .inl b

noncomputable def B : Board 1 Bool Unit where
  p := false
  label _ := here
  order _ := (has_order (Generated.initial reach)).choose
  positive _ := (has_order (Generated.initial reach)).choose_spec.1
  valid _ := by
    intro f h k
    simp only [here,back,dual,g] at h k
    grind
  saturated _ := sr_closed reach
  total _ v := ⟨(),by rw [loop_pre]; exact reach⟩

theorem empty_index_test (v : B.V ()) :
    ¬ ∃ q, (B.order ()).negs.get q = (all,g) ∧ (B.order ()).selects v q := by
  rintro ⟨q,h,_⟩
  exact Event.grand_unindexed (B.order ()) g (List.mem_iff_get.mpr ⟨q,h⟩)

theorem never (k : Nat) : ¬ B.mark e k () := by
  induction k with
  | zero =>
    change ¬ here (neg a)
    simp [here,g,back,dual,a]
  | succ k ih =>
    rintro (d|d)
    · exact ih d
    let v : B.V () := fun _ => ⟨0,B.positive ()⟩
    obtain ⟨⟨⟩,_,m⟩ := d v (.inl rfl)
    exact ih m

theorem no_derivation : ¬ B.Realized e.formula () :=
  fun h => (Board.realized_iff_marked (B := B) (e := e) (s := ()) (.inl rfl)).mp h |>.elim
    fun k m => never k m

#print axioms reach
#print axioms loop_pre
#print axioms empty_index_test
#print axioms never
#print axioms no_derivation
#print axioms Orders.finite_model
#print axioms Orders.literal_closed
end ATL.Hintikka.Tableau.TerminalTests

/-! With no eventualities, E1 alone can retain a root whose only
successor obligation contradicts itself. E2 is still necessary. -/
namespace ATL.Hintikka.Tableau.EmptyAgenda
open Form Minimality

def bad := conj a (neg a)
def seedX := next empty bad
def start : Label 1 Bool := (· = seedX)

theorem sr : SR false start start := by
  have n : HasNext start := ⟨empty,bad,.inl rfl⟩
  refine ⟨start,⟨fun _ => id,?_,fun _ h _ _ => h⟩,?_⟩
  · constructor <;> simp [start,seedX]
  · funext f
    simp [finish,n]

def z : Node seedX false := ⟨start,.initial sr⟩

theorem ok : consistent start := by simp [consistent,start,seedX]

theorem only {D : Label 1 Bool} (s : SR false start D) : D = start := by
  obtain ⟨E,m,rfl⟩ := s
  have a : Sub E start := m.least start (fun _ => id) (sr_closed sr) m.extendsSet
  have n : HasNext E := ⟨empty,bad,.inl (m.extendsSet _ rfl)⟩
  exact funext fun f => propext ⟨fun h => h.elim (a _) (fun k => (k.1 n).elim),
    fun h => .inl (m.extendsSet _ h)⟩

theorem impossible {D E : Label 1 Bool} (o : Order D) (v : o.Profile) (d : D seedX)
    (s : SR false (o.prestate false v) E) : ¬ consistent E := by
  obtain ⟨i,b⟩ := List.mem_iff_get.mp ((o.positive (empty,bad)).mpr d)
  have fire : o.fires v i := by
    intro x h
    unfold Order.owner at h
    rw [b] at h
    exact False.elim h
  have h : E bad := sr_contains s _ (.inl (.inl ⟨i,fire,by unfold Order.goal; rw [b]⟩))
  have a := (sr_closed s).unpack h
  exact fun c => c _ a.2 a.1

variable (O : Orders seedX false)

theorem singleton (s : Node seedX false) (h : O.first s) : s = z := by
  obtain ⟨i,c⟩ := h
  induction i with
  | root h => exact Subtype.ext (only h)
  | step _ u v h ih =>
    have eq := ih u
    subst_vars
    exact (impossible _ v (by exact rfl) h c).elim

theorem empty_list : O.Agenda [] := by
  refine ⟨.nil,fun e => ⟨(by simp),?_⟩⟩
  rintro ⟨s,h,d⟩
  rw [singleton O s h] at d
  change e.formula = seedX at d
  cases e <;> contradiction

theorem root_before : O.first z ∧ z.val seedX := ⟨⟨.root sr,ok⟩,rfl⟩

theorem root_after : ¬ O.IsOpen [] := by
  rintro ⟨s,h,d⟩
  have u := O.stable_final []
  obtain ⟨t,a,k⟩ := u.serial s h (fun _ => ⟨0,(O.menu s).1⟩)
  exact impossible _ _ d k (u.initial t a).2

#print axioms empty_list
#print axioms root_before
#print axioms root_after
end ATL.Hintikka.Tableau.EmptyAgenda
