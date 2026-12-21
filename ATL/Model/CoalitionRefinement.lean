import ATL.Model.PairRefinement
import ATL.Model.PositiveSimulation

namespace ATL.Model.Refinement
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (F B : (Agent → Prop) → Prop)

/-! AHKV98, Theorems 3 and 8. Start with atomic agreement and
delete pairs failing either requested direction. A move has to be
chosen before its opponent replies. -/

def test (R : S → T → Prop) (s : S) (t : T) :=
  ∀ C, F C → ∀ m : M.CoalitionMove C s, ∃ k : N.CoalitionMove C t,
    ∀ v, N.moveOutcome C t k v → ∃ u, M.moveOutcome C s m u ∧ R u v

def atoms (s : S) (t : T) := ∀ p, M.label s p ↔ N.label t p

def prune (R : S → T → Prop) (s : S) (t : T) :=
  R s t ∧ test M N F R s t ∧ test N M B (fun v u => R u v) t s

def round : Nat → S → T → Prop
  | 0 => atoms M N
  | n+1 => prune M N F B (round n)

theorem mono {R R' : S → T → Prop} (inc : ∀ s t, R s t → R' s t) (s t)
    (h : test M N F R s t) : test M N F R' s t := by
  intro C hc m
  obtain ⟨k,g⟩ := h C hc m
  refine ⟨k,fun v hv => ?_⟩
  obtain ⟨u,hu,r⟩ := g v hv
  exact ⟨u,hu,inc _ _ r⟩

theorem down (n : Nat) (s t) : round M N F B (n+1) s t → round M N F B n s t :=
  fun h => h.1

theorem labels (n : Nat) (s t) : round M N F B n s t → atoms M N s t := by
  induction n with
  | zero => exact id
  | succ n ih => exact fun h => ih (down M N F B n s t h)

theorem stable (xs : List S) (ys : List T) (cx : ∀ s, s ∈ xs) (cy : ∀ t, t ∈ ys) :
    let n := xs.length*ys.length
    round M N F B n = round M N F B (n+1) :=
  PairRefinement.rectangle xs ys cx cy _ (down M N F B)
    (fun _ h => congrArg (prune M N F B) h)

structure Closed (R : S → T → Prop) : Prop where
  agree : ∀ ⦃s t⦄, R s t → atoms M N s t
  forth : ∀ C, F C → M.MatchesFor N.toGame R C
  back : ∀ C, B C → N.MatchesFor M.toGame (fun v u => R u v) C

theorem survives {R : S → T → Prop} (h : Closed M N F B R) (n : Nat) :
    ∀ s t, R s t → round M N F B n s t := by
  induction n with
  | zero => exact fun _ _ r => h.agree r
  | succ n ih =>
    intro s t r
    exact ⟨ih _ _ r,mono M N F ih s t (fun C c => h.forth C c r),
      mono N M B (R := fun v u => R u v) (fun v u => ih u v) t s (fun C c => h.back C c r)⟩

theorem closed (n : Nat) (e : round M N F B n = round M N F B (n+1)) :
    Closed M N F B (round M N F B n) where
  agree := fun {_ _} => labels M N F B n _ _
  forth C c := by
    intro s t h
    rw [e] at h
    exact h.2.1 C c
  back C c := by
    intro t s h
    rw [e] at h
    exact h.2.2 C c

theorem greatest (xs : List S) (ys : List T) (cx : ∀ s, s ∈ xs) (cy : ∀ t, t ∈ ys)
    (s : S) (t : T) :
    round M N F B (xs.length*ys.length) s t ↔ ∃ R, Closed M N F B R ∧ R s t :=
  ⟨fun h => ⟨_,closed M N F B _ (stable M N F B xs ys cx cy),h⟩,
    fun ⟨_,c,h⟩ => survives M N F B c _ s t h⟩

end ATL.Model.Refinement
