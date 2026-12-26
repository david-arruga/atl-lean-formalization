import ATL.Satisfiability.HintikkaRanks

/-! E3 marking on a fixed board. The round-zero test mentions only the
target, as on GS09 p. 27. Soundness requires an occurrence at the vertex
being queried. Its continuation propagates the occurrence to each witness. -/
namespace ATL.Hintikka.Tableau
open Form
variable {n : Nat} {P S : Type}

inductive Event (n : Nat) (P : Type) where
  | reach (C : Fin n → Prop) (a b : Board.F n P)
  | fail (C : Fin n → Prop) (a : Board.F n P)

namespace Event

def formula : Event n P → Board.F n P
  | reach C a b => «until» C a b
  | fail C a => neg (always C a)

def target : Event n P → Board.F n P
  | reach _ _ b => b
  | fail _ a => neg a

/-- Only proper negatives have indices. For the grand coalition use the
positive empty-coalition dual, present by downward saturation when pending. -/
def fires {D : Label n P} (o : Order D) (v : o.Profile) : Event n P → Prop
  | reach C a b => ∃ i, o.pos.get i = (C,«until» C a b) ∧ o.fires v i
  | fail C a => C = (fun _ => True) ∨ ∃ q, o.negs.get q = (C,always C a) ∧ o.selects v q

theorem pending (e : Event n P) (D : Label n P) :
    Board.pending D e.formula ↔ D e.formula ∧ ¬ D e.target := by
  cases e <;> rfl

theorem of_pending {D : Label n P} {f : Board.F n P} (a : Board.pending D f) :
    ∃ e : Event n P, e.formula = f := by
  unfold Board.pending at a
  split at a
  · exact ⟨.reach _ _ _,rfl⟩
  · exact ⟨.fail _ _,rfl⟩
  · contradiction

theorem grand_unindexed {D : Label n P} (o : Order D) (f : Board.F n P) :
    (fun _ => True,f) ∉ o.negs := by
  intro m
  obtain ⟨a,h⟩ := ((o.negative _).mp m).2
  exact h trivial

theorem grand_dual {D : Label n P} (o : Order D) (d : Closed D) (a : Board.F n P)
    (h : Board.pending D (neg (always (fun _ => True) a))) (v : o.Profile) :
    (fail (fun _ => True) a).fires o v ↔
      ∃ i, o.pos.get i = (fun _ => False,neg (always (fun _ => True) a)) ∧ o.fires v i := by
  refine ⟨fun _ => ?_,fun _ => .inl rfl⟩
  obtain ⟨i,k⟩ := List.mem_iff_get.mp
    ((o.positive (fun _ => False,neg (always (fun _ => True) a))).mpr
      (d.grand _ ((d.fail _ _ h.1).resolve_left h.2)))
  refine ⟨i,k,fun x b => ?_⟩
  unfold Order.owner at b
  rw [k] at b
  exact False.elim b

end Event
namespace Board
variable (B : Board n P S) (e : Event n P)

theorem follows_event (s : S) (v : B.V s) :
    B.follows s v e.formula ↔ e.fires (B.order s) v := by
  cases e <;> rfl

theorem carry {s t : S} {v : B.V s} (h : pending (B.label s) e.formula)
    (w : e.fires (B.order s) v) (d : B.edge s v t) : B.label t e.formula := by
  cases e with
  | reach C a b => exact yes_child d (C := C) w
  | fail C a => exact no_child d (fail_step h) w

def mark : Nat → S → Prop
  | 0, s => B.label s e.target
  | k+1, s => mark k s ∨ ∀ v, e.fires (B.order s) v →
      ∃ t, B.edge s v t ∧ mark k t

variable {B e} {s : S} {k : Nat}

theorem marked_realized (occ : B.label s e.formula) (m : B.mark e k s) :
    B.Realized e.formula s := by
  induction k generalizing s with
  | zero => exact .hit occ (fun h => ((e.pending _).mp h).2 m)
  | succ k ih =>
    rcases m with m|m
    · exact ih occ m
    by_cases h : pending (B.label s) e.formula
    · have r (v : B.V s) (w : B.follows s v e.formula) :=
        m v ((B.follows_event e s v).mp w)
      refine .step occ h (fun v w => (r v w).choose) (fun v w => (r v w).choose_spec.1) ?_
      intro v w
      exact ih (B.carry e h ((B.follows_event e s v).mp w) (r v w).choose_spec.1)
        (r v w).choose_spec.2
    · exact .hit occ h

theorem mark_grow {j : Nat} (le : k ≤ j) (m : B.mark e k s) : B.mark e j s := by
  induction le with
  | refl => exact m
  | step _ ih => exact Or.inl ih

theorem target_mark (k : Nat) (m : B.label s e.target) : B.mark e k s :=
  mark_grow (Nat.zero_le k) m

theorem layer_mark (occ : B.label s e.formula) (r : B.layer e.formula k s) :
    B.mark e k s := by
  induction k generalizing s with
  | zero =>
    exact Classical.byContradiction fun h => r ((e.pending _).mpr ⟨occ,h⟩)
  | succ k ih =>
    by_cases a : B.label s e.target
    · exact target_mark _ a
    have h := (e.pending _).mpr ⟨occ,a⟩
    rw [layer] at r
    refine Or.inr fun v w => ?_
    obtain ⟨t,d,l⟩ := r.resolve_left (fun b => b h) v ((B.follows_event e s v).mpr w)
    exact ⟨t,d,ih (B.carry e h w d) l⟩

theorem realized_iff_marked (occ : B.label s e.formula) :
    B.Realized e.formula s ↔ ∃ k, B.mark e k s := by
  refine ⟨fun r => ?_,fun ⟨_,m⟩ => marked_realized occ m⟩
  obtain ⟨k,h⟩ := finite_rank r
  exact ⟨k,layer_mark occ h⟩

end Board
end ATL.Hintikka.Tableau
