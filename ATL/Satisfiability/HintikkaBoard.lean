import ATL.Satisfiability.HintikkaTableau
import ATL.Model.ImageFinitePositional

/-! The surviving graph with a single order per label. For the unindexed
grand negative next, use the empty-coalition dual which fires everywhere. -/
namespace ATL.Hintikka.Tableau
open Form

structure Board (n : Nat) (P S : Type) where
  p : P
  label : S → Label n P
  order : ∀ s, Order (label s)
  positive : ∀ s, 0 < (order s).width
  valid : ∀ s, consistent (label s)
  saturated : ∀ s, Closed (label s)
  total : ∀ s (v : (order s).Profile), ∃ t, SR p ((order s).prestate p v) (label t)

namespace Board
variable {n : Nat} {P S : Type} (B : Board n P S)
abbrev F (n : Nat) (P : Type) := Form (Fin n) P
abbrev V (s : S) := (B.order s).Profile
def edge (s : S) (v : B.V s) (t : S) :=
  SR B.p ((B.order s).prestate B.p v) (B.label t)

def yes (s : S) (C : Fin n → Prop) (f : F n P) (v : B.V s) :=
  ∃ i, (B.order s).pos.get i = (C,f) ∧ (B.order s).fires v i

def no (s : S) (C : Fin n → Prop) (f : F n P) (v : B.V s) :=
  C = (fun _ => True) ∨ ∃ q, (B.order s).negs.get q = (C,f) ∧ (B.order s).selects v q

theorem yes_force {s : S} {C : Fin n → Prop} {f : F n P} (d : B.label s (next C f)) :
    ∃ m : (a : Fin n) → C a → Fin (B.order s).width, ∀ v : B.V s,
      (∀ a h, v a = m a h) → B.yes s C f v := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp (((B.order s).positive (C,f)).mpr d)
  refine ⟨fun _ _ => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩,fun v b =>
    ⟨i,e,fun a h => ?_⟩⟩
  unfold Order.owner at h
  rw [e] at h
  exact congrArg Fin.val (b a h)

theorem no_reply {s : S} {C : Fin n → Prop} {f : F n P} (d : B.label s (neg (next C f)))
    (m : (a : Fin n) → C a → Fin (B.order s).width) :
    ∃ v : B.V s, (∀ a h, v a = m a h) ∧ B.no s C f v := by
  by_cases out : ∃ a, ¬ C a
  · obtain ⟨q,e⟩ := List.mem_iff_get.mp (((B.order s).negative (C,f)).mpr ⟨d,out⟩)
    obtain ⟨v,h,r,k⟩ := MoveTable.reply (m := (B.order s).pos.length)
      (Nat.le_refl _) C out q m
    refine ⟨v,h,.inr ⟨q,e,k,fun a b => (r a ?_).1⟩⟩
    unfold Order.challenged at b
    rw [e] at b
    exact b
  · have eq : C = fun _ => True := funext fun a => propext ⟨fun _ => trivial,
      fun _ => Classical.byContradiction fun c => out ⟨a,c⟩⟩
    subst C
    exact ⟨fun a => m a trivial,fun _ _ => rfl,.inl rfl⟩

variable {B} {s t : S} {v : B.V s} {C : Fin n → Prop} {f : F n P}

theorem yes_child (e : B.edge s v t) (h : B.yes s C f v) : B.label t f := by
  obtain ⟨i,k,b⟩ := h
  exact sr_contains e _ (.inl (.inl ⟨i,b,by unfold Order.goal; rw [k]⟩))

theorem no_child (e : B.edge s v t) (d : B.label s (neg (next C f)))
    (h : B.no s C f v) : B.label t (neg f) := by
  rcases h with rfl|⟨q,k,b⟩
  · obtain ⟨i,k⟩ := List.mem_iff_get.mp (((B.order s).positive
      (fun _ => False,neg f)).mpr ((B.saturated s).grand _ d))
    apply yes_child e (C := fun _ => False)
    refine ⟨i,k,fun a b => ?_⟩
    unfold Order.owner at b
    rw [k] at b
    exact False.elim b
  · exact sr_contains e _ (.inl (.inr ⟨q,b,by unfold Order.target; rw [k]⟩))

def pending (D : Label n P) : F n P → Prop
  | «until» C a b => D («until» C a b) ∧ ¬ D b
  | neg (always C a) => D (neg (always C a)) ∧ ¬ D (neg a)
  | _ => False

def follows (B : Board n P S) (s : S) (v : B.V s) : F n P → Prop
  | «until» C a b => B.yes s C («until» C a b) v
  | neg (always C a) => B.no s C (always C a) v
  | _ => False

theorem until_step {a b : F n P} (h : pending (B.label s) («until» C a b)) :
    B.label s a ∧ B.label s (next C («until» C a b)) :=
  (B.saturated s).unpack (((B.saturated s).progress _ _ _ h.1).resolve_left h.2)

theorem fail_step {a : F n P} (h : pending (B.label s) (neg (always C a))) :
    B.label s (neg (next C (always C a))) :=
  ((B.saturated s).fail _ _ h.1).resolve_left h.2

end Board
end ATL.Hintikka.Tableau
