import ATL.Satisfiability.HintikkaEconomy

/-! Why the unindexed grand case matters. Omitting its E3 test
admits an unsatisfiable tight input. This is a test of a possible
completion of the missing index convention, not a quotation of GS09. -/
namespace ATL.Hintikka.Tableau.Grand
open Form
abbrev T := Form (Fin 1) Bool
def a : T := atom false
def all : Fin 1 → Prop := fun _ => True
def empty : Fin 1 → Prop := fun _ => False
def g := always all a
def e : Event 1 Bool := .fail all a
def body := conj a (neg g)
def theta := always empty body
def loop := next empty theta
def back := neg (next all g)
def dual := next empty (neg g)
def state (x : T) := x = theta ∨ x = loop ∨ x = body ∨ x = a ∨
  x = neg (neg (neg g)) ∨ x = neg g ∨ x = back ∨ x = dual

theorem impossible {S : Type} (M : Model (Fin 1) S Bool) (x : S) :
    ¬ extended M x theta := by
  intro h
  have inv (y : S) (d : extended M y theta) : extended M y a ∧ extended M y (neg g) :=
    (extended_conj ..).mp ((extended_always M y empty body).mp d).1
  apply (inv x h).2
  apply M.safe_of_invariant all _ (fun y => extended M y theta) _ x h
  intro y u
  obtain ⟨m,r⟩ := (of_model M).next y _ _ ((extended_always M y empty body).mp u).2
  exact ⟨(inv y u).1,fun i _ => Classical.choice (M.actionNonempty y i),
    fun j _ => r j (fun _ z => False.elim z)⟩

theorem valid : consistent state := by
  intro x h d
  simp [state,theta,loop,body,back,dual,g,a,conj] at h d
  grind

theorem down : Closed state := by
  constructor <;> simp only [state,theta,loop,body,back,dual,g,a,conj] <;> try grind
  intro f h
  simp at h
  rw [h.2]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))

theorem forced {E : Label 1 Bool} (d : Closed E) (root : E theta) (sub : Sub E state) :
    Sub state E := by
  obtain ⟨b,l⟩ := d.persist _ _ root
  have u : E a ∧ E (neg (neg (neg g))) := d.refute _ _ b
  have t := d.double _ u.2
  have k : E back := (d.fail _ _ t).resolve_left (fun w => valid a (sub _ w) (sub _ u.1))
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact root
  · exact l
  · exact b
  · exact u.1
  · exact u.2
  · exact t
  · exact k
  · exact d.grand _ k

theorem expand {D : Label 1 Bool} (r : D theta) (s : Sub D state) : SR false D state := by
  have h : HasNext state := ⟨empty,theta,.inl (.inr (.inl rfl))⟩
  refine ⟨state,⟨s,down,fun _ m d sub => forced d (m _ r) sub⟩,?_⟩
  funext x
  simp [finish,h]

theorem root : SR false (· = theta) state := expand rfl (fun _ h => .inl h)

theorem self (o : Order state) (v : o.Profile) : SR false (o.prestate false v) state := by
  obtain ⟨i,k⟩ := List.mem_iff_get.mp
    ((o.positive (empty,theta)).mpr (.inr (.inl rfl)))
  have fire : o.fires v i := by
    intro x h
    unfold Order.owner at h
    rw [k] at h
    exact False.elim h
  have b : o.bodies v theta := .inl ⟨i,fire,by unfold Order.goal; rw [k]⟩
  apply expand (.inl b)
  rintro f ((⟨j,_,rfl⟩|⟨q,_,rfl⟩)|⟨h,_⟩)
  · have u := o.low_mem j
    simp only [state,theta,loop,body,back,dual,g,a,conj] at u ⊢
    grind
  · obtain ⟨u,x,c⟩ := o.high_mem q
    simp [state,theta,loop,body,back,dual,g,a,conj] at u
    rw [u.1] at c
    exact (c trivial).elim
  · exact (h ⟨_,b⟩).elim

theorem only (u : Event 1 Bool) (h : state u.formula) : u = e := by
  cases u <;> simp [Event.formula,state,theta,loop,body,back,dual,g,a,conj,e] at h ⊢
  exact h

def z : Node theta false := ⟨state,.initial root⟩

variable (O : Orders theta false)

theorem keep2 {A : PoolOf theta false} (h : A z) : O.e2 A z :=
  ⟨h,fun v => ⟨z,h,self _ v⟩⟩

theorem keep_pass {l : List (Event 1 Bool)} (skip : e ∉ l) {A : PoolOf theta false}
    (h : A z) : O.pass l A z := by
  induction l generalizing A with
  | nil => exact h
  | cons u l ih =>
    simp at skip
    exact ih skip.2 (keep2 O (A := O.e3 u A) ⟨h,fun m => (skip.1 (only u m).symm).elim⟩)

theorem skipped {l : List (Event 1 Bool)} (skip : e ∉ l) : O.IsOpen l := by
  refine ⟨z,?_,.inl rfl⟩
  suffices ∀ k, O.stages l k z from this _
  intro k
  induction k with
  | zero => exact ⟨.root root,valid⟩
  | succ k ih =>
    cases l with
    | nil => exact keep2 O ih
    | cons u l => exact keep_pass O skip ih

theorem rejected {l : List (Event 1 Bool)} (h : O.Agenda l) : ¬ O.IsOpen l := by
  intro d
  obtain ⟨S,M,x,xs,_,m,_,b⟩ := Orders.finite_model h d
  rw [M.satisfiesPositional_eq_of_imageFinite (fun _ => ⟨xs,fun _ => m _⟩)] at b
  exact impossible M x b

end ATL.Hintikka.Tableau.Grand
