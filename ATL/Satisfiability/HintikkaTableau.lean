import ATL.Satisfiability.HintikkaFusion

/-! Construction after redirecting the arrows (PR). Generated allows
every legal ordering at each step. This overapproximates any fixed
choice of one order per state. It is useful for uniform bounds. -/
namespace ATL.Hintikka.Tableau
open Form
variable {n : Nat} {P S : Type}
abbrev Label (n : Nat) (P : Type) := SetOf (Fin n) P

def consistent (D : Label n P) := ∀ f, D (neg f) → ¬ D f

inductive Generated (f : Form (Fin n) P) (p : P) : Label n P → Prop where
  | initial {D} : SR p (· = f) D → Generated f p D
  | step {D E} : Generated f p D → consistent D → (o : Order D) → (v : o.Profile) →
      SR p (o.prestate p v) E → Generated f p E

def vocabulary (f : Form (Fin n) P) (p : P) := kit f ++ kit (serial p)
def allowed (f : Form (Fin n) P) (p : P) : Label n P := (· ∈ vocabulary f p)

theorem bound_length (f : Form (Fin n) P) (p : P) :
    (vocabulary f p).length ≤ 11 * size f + 9 := by
  have := kit_size f
  simp only [vocabulary,serial,top,kit,pair,stepPool,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem enough (f : Form (Fin n) P) (p : P) : Enough (allowed f p) := by
  intro u h v d
  rcases List.mem_append.mp h with a|a
  · exact List.mem_append_left _ (sufficient f _ a _ d)
  · exact List.mem_append_right _ (sufficient (serial p) _ a _ d)

theorem serial_allowed (f : Form (Fin n) P) (p : P) : allowed f p (serial p) :=
  List.mem_append_right _ (signs (serial p)).1

variable {f : Form (Fin n) P} {p : P} {D E : Label n P}

theorem bounded (h : Generated f p D) : Sub D (allowed f p) := by
  induction h with
  | initial a =>
    exact sr_bound a (enough f p) (by intro x e; rw [e]; exact List.mem_append_left _ (signs f).1)
      (serial_allowed f p)
  | step _ _ o v a ih =>
    exact sr_bound a (enough f p) (o.pre_bound (enough f p) ih (serial_allowed f p) v)
      (serial_allowed f p)

theorem has_order (h : Generated f p D) :
    ∃ o : Order D, 0 < o.width ∧ o.width ≤ 2 * (11 * size f + 9) := by
  obtain ⟨o,b,c⟩ := order_exists _ (bounded h)
  refine ⟨o,?_,?_⟩
  · cases h with
    | initial a | step _ _ _ _ a => exact o.width_pos a
  · have := bound_length f p
    unfold Order.width
    omega

theorem sr_sub_model (p : P) (M : Model (Fin n) S P) (s : S)
    (bound : Sub E (allowed f p)) (h : Sub E (extended M s)) :
    ∃ R, SR p E R ∧ Sub R (extended M s) := by
  obtain ⟨l,_,e,_⟩ := enumerate E _ bound
  have eq : E = (· ∈ l) := funext fun a => propext (e a).symm
  rw [eq] at h ⊢
  exact sr_model p M s l h

theorem initial_model (M : Model (Fin n) S P) (s : S) (h : extended M s f) (p : P) :
    ∃ D, Generated f p D ∧ D f ∧ Sub D (extended M s) := by
  obtain ⟨R,a,b⟩ := sr_sub_model (f := f) (E := (· = f)) p M s
    (by intro x e; rw [e]; exact List.mem_append_left _ (signs f).1) (by rintro _ rfl; exact h)
  exact ⟨R,.initial a,sr_contains a _ rfl,b⟩

theorem local_survival (g : Generated f p D) (M : Model (Fin n) S P) (s : S)
    (h : Sub D (extended M s)) :
    consistent D ∧ ∀ (o : Order D) (v : o.Profile),
      ∃ E j, SR p (o.prestate p v) E ∧ Generated f p E ∧ Sub E (extended M (M.next s j)) := by
  have c : consistent D := fun _ a b => (of_model M).consistent s _ (h _ a) (h _ b)
  refine ⟨c,fun o v => ?_⟩
  obtain ⟨j,b⟩ := o.next_model M s h p v
  obtain ⟨R,k,l⟩ := sr_sub_model p M _ (o.pre_bound (enough f p) (bounded g)
    (serial_allowed f p) v) b
  exact ⟨R,j,k,.step g c o v k,l⟩

end ATL.Hintikka.Tableau
