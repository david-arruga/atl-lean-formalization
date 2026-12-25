import ATL.Satisfiability.HintikkaState

/-! GS09 (Next), step 1. Both orders are arbitrary and have no duplicates.
The grand coalition's negative requests are handled by alpha expansion. -/
namespace ATL.Hintikka
open Form

theorem enumerate {X : Type} (R : X → Prop) (l : List X) (cover : ∀ x, R x → x ∈ l) :
    ∃ r : List X, r.Nodup ∧ (∀ x, x ∈ r ↔ R x) ∧ r.length ≤ l.length := by
  classical
  induction l generalizing R with
  | nil => exact ⟨[],by simp,fun x => ⟨by simp,cover x⟩,Nat.le_refl _⟩
  | cons a t ih =>
    obtain ⟨r,d,h,b⟩ := ih (fun x => R x ∧ x ≠ a)
      (fun x e => (List.mem_cons.mp (cover x e.1)).resolve_left e.2)
    by_cases g : R a
    · exact ⟨a :: r,List.nodup_cons.mpr ⟨by simp [h],d⟩,fun x => by
        rw [List.mem_cons,h]; grind,Nat.succ_le_succ b⟩
    · exact ⟨r,d,fun x => by rw [h]; grind,Nat.le.step b⟩

namespace Tableau
variable {n : Nat} {P : Type}

abbrev Request (n : Nat) (P : Type) := (Fin n → Prop) × Form (Fin n) P

structure Order (D : SetOf (Fin n) P) where
  pos : List (Request n P)
  negs : List (Request n P)
  posDistinct : pos.Nodup
  negDistinct : negs.Nodup
  positive : ∀ r, r ∈ pos ↔ D (next r.1 r.2)
  negative : ∀ r, r ∈ negs ↔ D (neg (next r.1 r.2)) ∧ ∃ a, ¬ r.1 a

variable {D : SetOf (Fin n) P}

def request : Form (Fin n) P → Option (Request n P)
  | next C f | neg (next C f) => some (C,f)
  | _ => none

theorem order_exists (l : Pool (Fin n) P) (bound : Sub D (· ∈ l)) :
    ∃ o : Order D, o.pos.length ≤ l.length ∧ o.negs.length ≤ l.length := by
  let t := l.filterMap request
  have b : t.length ≤ l.length := List.length_filterMap_le _ _
  obtain ⟨u,i,h,k⟩ := enumerate (fun r : Request n P => D (next r.1 r.2)) t
    (fun r e => List.mem_filterMap.mpr ⟨_,bound _ e,rfl⟩)
  obtain ⟨v,j,g,m⟩ := enumerate (fun r : Request n P =>
      D (neg (next r.1 r.2)) ∧ ∃ a, ¬ r.1 a) t
    (fun r e => List.mem_filterMap.mpr ⟨_,bound _ e.1,rfl⟩)
  exact ⟨⟨u,v,i,j,h,g⟩,Nat.le_trans k b,Nat.le_trans m b⟩

namespace Order
variable (o : Order D)

abbrev width := o.pos.length + o.negs.length
abbrev Profile := Fin n → Fin o.width
abbrev Low := Fin o.pos.length
abbrev High := Fin o.negs.length

theorem width_pos {p : P} {E : SetOf (Fin n) P} (sr : SR p E D) : 0 < o.width := by
  have pos (C f) (h : D (next C f)) : 0 < o.width := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp ((o.positive (C,f)).mpr h)
    have := i.isLt
    unfold width
    omega
  obtain ⟨C,f,h|h⟩ := sr_next sr
  · exact pos C f h
  by_cases outside : ∃ a, ¬ C a
  · obtain ⟨i,_⟩ := List.mem_iff_get.mp ((o.negative (C,f)).mpr ⟨h,outside⟩)
    have := i.isLt
    unfold width
    omega
  · have eq : C = fun _ => True := funext fun a => propext ⟨fun _ => trivial,
      fun _ => Classical.byContradiction fun c => outside ⟨a,c⟩⟩
    subst C
    exact pos _ _ ((sr_closed sr).grand _ h)

end Order
end Tableau
end ATL.Hintikka
