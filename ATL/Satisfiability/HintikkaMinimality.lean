import ATL.Satisfiability.HintikkaRealization

/-! Test of the literal inclusion-minimal SR in GS09 Section 4.2
against Definition 4.7. No tautology padding or negative next-time
formula is involved. All profiles and all orders are quantified. -/
namespace ATL.Hintikka.Minimality
open Form Tableau

abbrev T := Form (Fin 1) Bool
def a : T := atom false
def b : T := atom true
def all : Fin 1 → Prop := fun _ => True
def empty : Fin 1 → Prop := fun _ => False
def u := «until» all a b
def x := next all u
def delay := conj a x
def body := conj u delay
def seed := always empty body
def loop := next empty seed

def node (f : T) : Prop :=
  f = seed ∨ f = loop ∨ f = body ∨ f = u ∨ f = neg (neg delay) ∨
  f = delay ∨ f = a ∨ f = neg (neg x) ∨ f = x

theorem node_closed : Closed node := by
  constructor <;> simp only [node,seed,loop,body,delay,conj,u,x,a,b] <;> grind

theorem forced {D : T → Prop} (d : Closed D) (s : D seed) : Sub node D := by
  have g : D body ∧ D loop := d.persist _ _ s
  have h : D u ∧ D (neg (neg delay)) := d.refute _ _ g.1
  have e := d.double _ h.2
  have k : D a ∧ D (neg (neg x)) := d.refute _ _ e
  intro f r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s
  · exact g.2
  · exact g.1
  · exact h.1
  · exact h.2
  · exact e
  · exact k.1
  · exact k.2
  · exact d.double _ k.2

theorem unique {F D : T → Prop} {p : Bool} (s : F seed) (bnd : Sub F node)
    (sr : SR p F D) : D = node := by
  obtain ⟨R,m,rfl⟩ := sr
  have l := forced m.saturated (m.extendsSet _ s)
  have r := m.least node bnd node_closed l
  have step : HasNext R := ⟨empty,seed,.inl (l loop (.inr (.inl rfl)))⟩
  exact funext fun f => propext ⟨fun h => (h.elim (r f) fun t => (t.1 step).elim),
    fun h => .inl (l f h)⟩

theorem absent : ¬ node b := by
  simp [node,b,seed,loop,body,u,delay,x,conj,a]

theorem successors (o : Order node) (p : Bool) (v : o.Profile) :
    o.prestate p v seed ∧ Sub (o.prestate p v) node := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp ((o.positive (empty,seed)).mpr (.inr (.inl rfl)))
  have fire : o.fires v i := by
    intro z h
    unfold Order.owner at h
    rw [e] at h
    exact False.elim h
  have hit : o.bodies v seed := .inl ⟨i,fire,by unfold Order.goal; rw [e]⟩
  refine ⟨.inl hit,?_⟩
  rintro f ((⟨j,_,rfl⟩|⟨q,_,rfl⟩)|⟨k,_⟩)
  · have g := o.low_mem j
    simp [node,seed,loop,body,conj,u,x,delay,a] at g ⊢
    grind
  · have g := (o.high_mem q).1
    simp [node,seed,loop,body,conj,u,x,delay,a] at g
  · exact (k ⟨_,hit⟩).elim

theorem only_node {D : T → Prop} {p : Bool} (g : Generated seed p D) : D = node := by
  induction g with
  | initial sr => exact unique (F := (· = seed)) rfl (fun _ e => .inl e) sr
  | step h c o v sr ih =>
    subst_vars
    exact unique (successors o _ v).1 (successors o _ v).2 sr

theorem eliminated (p : Bool) : ¬ SurvivesUntil seed p := by
  rintro ⟨V,⟨D,d,_⟩,reach,ok⟩
  have miss (E) (h : V E) : ¬ E b := (only_node (reach E h)).symm ▸ absent
  have k : D u := by rw [only_node (reach D d)]; simp [node]
  exact no_target miss (ok D d all a b k)

def one : Model (Fin 1) Unit Bool where
  Action _ _ := Fin 1
  actionNonempty _ _ := ⟨0⟩
  next _ _ := ()
  label _ _ := True

theorem satisfies (s : Unit) : extended one s seed := by
  have now (t : Unit) : extended one t u := (extended_until one t all a b).mpr (.inl trivial)
  have every (t : Unit) : extended one t body := by
    refine (extended_conj ..).mpr ⟨now t,(extended_conj ..).mpr ⟨trivial,?_⟩⟩
    rw [extended,x,core,one.satisfies_next_iff_cpre]
    exact ⟨fun _ _ => (0 : Fin 1),fun _ _ => now _⟩
  change one.Satisfies (.always empty (core body)) s
  apply one.safe_of_invariant empty _ (fun _ => True) _ s trivial
  exact fun t _ => ⟨every t,fun _ _ => (0 : Fin 1),fun _ _ => trivial⟩

theorem actual (p : Bool) : Generated seed p node ∧ Sub node (extended one ()) := by
  obtain ⟨D,g,_,h⟩ := initial_model one () (satisfies ()) p
  have e := only_node g
  subst D
  exact ⟨g,h⟩

theorem obstruction (p : Bool) : one.Satisfies (core seed) () ∧ ¬ SurvivesUntil seed p :=
  ⟨satisfies (),eliminated p⟩

end ATL.Hintikka.Minimality
