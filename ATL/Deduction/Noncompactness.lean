import ATL.Completeness.LocalLabels
import ATL.CTL.Embedding

/-! Limit of finite-premise completeness. A single player and atom suffice.
The witnesses are numbered finite CGSs. The obstruction works on arbitrary
state and action spaces, under the ordinary infinite-outcome semantics. -/
namespace ATL.Noncompactness

abbrev Sentence := Formula (Fin 1) (Fin 1)
def empty : Fin 1 → Prop := fun _ => False
def goal : Sentence := .eventually 0 empty (.atom 0)

def delay : Nat → Sentence
  | 0 => .neg (.atom 0)
  | n+1 => .next empty (delay n)

def premises (f : Sentence) : Prop := f = goal ∨ ∃ n, f = delay n

def Holds {S : Type} (M : Model (Fin 1) S (Fin 1)) (s : S) (Γ : Sentence → Prop) :=
  ∀ f, Γ f → M.Satisfies f s

/-- On an arbitrary legal path the empty coalition cannot exclude any
step. Induct at an arbitrary offset to keep the very same path. -/
theorem along {S : Type} (M : Model (Fin 1) S (Fin 1)) {s : S} {path : Nat → S}
    (h : CTL.PathFrom M.Edge s path) (n i : Nat)
    (sat : M.Satisfies (delay n) (path i)) : ¬ M.label (path (i+n)) 0 := by
  induction n generalizing i with
  | zero => exact sat
  | succ n ih =>
    obtain ⟨j,e⟩ := h.2 i
    have step := (M.cpre_empty_iff _ _).mp ((M.satisfies_next_iff_cpre _ _ _).mp sat) j
    rw [e] at step
    rw [show i+n.succ = i+1+n by omega]
    exact ih (i+1) step

theorem no_model {S : Type} (M : Model (Fin 1) S (Fin 1)) (s : S) :
    ¬ Holds M s premises := by
  intro all
  obtain ⟨F,win⟩ := (M.satisfies_eventually_iff 0 empty (.atom 0) s).mp
    (all goal (Or.inl rfl))
  obtain ⟨path,out⟩ := M.outcome_nonempty empty s F
  obtain ⟨n,hit⟩ := win path out
  have wait : M.Satisfies (delay n) (path 0) := by
    rw [out.1]
    exact all _ (Or.inr ⟨n,rfl⟩)
  have miss := along M (M.pathFrom_of_outcome out) n 0 wait
  rw [Nat.zero_add] at miss
  exact miss hit

/-- The state is the remaining distance to p. Zero has a self-loop. -/
def chain (d : Nat) : FiniteCGS 1 (d+1) 1 where
  players_pos := by decide
  moveCount _ _ := 1
  moves_pos _ _ := by decide
  label s _ := s.val = 0
  transition s _ := ⟨s.val-1,by omega⟩

theorem clock {d : Nat} {s : Fin (d+1)} {path : Nat → Fin (d+1)}
    (h : CTL.PathFrom (chain d).toModel.Edge s path) (i : Nat) :
    (path i).val = s.val-i := by
  induction i with
  | zero => rw [h.1,Nat.sub_zero]
  | succ i ih =>
    obtain ⟨j,e⟩ := h.2 i
    rw [← e]
    change (path i).val-1 = _
    omega

theorem eventual (d : Nat) (s : Fin (d+1)) : (chain d).toModel.Satisfies goal s := by
  apply ((chain d).toModel.satisfies_eventually_iff 0 empty (.atom 0) s).mpr
  apply ((chain d).toModel.enforces_iff_pathQuantifier .all s _).mpr
  intro path h
  refine ⟨s.val,?_⟩
  change (path s.val).val = 0
  rw [clock h,Nat.sub_self]

theorem delay_iff (d n : Nat) (s : Fin (d+1)) :
    (chain d).toModel.Satisfies (delay n) s ↔ n < s.val := by
  induction n generalizing s with
  | zero =>
    change (¬ s.val = 0) ↔ 0 < s.val
    omega
  | succ n ih =>
    rw [delay,Model.satisfies_next_iff_cpre]; unfold empty; rw [Game.cpre_empty_iff]
    constructor
    · intro h
      have := (ih _).mp (h (fun _ => (0 : Fin 1)))
      change n < s.val-1 at this
      omega
    · intro h j
      apply (ih _).mpr
      change n < s.val-1
      omega

/-- Finite fragments are lists, with repetitions allowed. The bound is
strict, so delay zero forces the initial state to be unlabelled. -/
theorem bounded (fs : List Sentence) (sub : ∀ f ∈ fs, premises f) :
    ∃ d : Nat, ∀ f ∈ fs, f = goal ∨ ∃ n < d, f = delay n := by
  induction fs with
  | nil => exact ⟨0,by simp⟩
  | cons f fs ih =>
    obtain ⟨d,h⟩ := ih (fun g hg => sub g (List.mem_cons_of_mem _ hg))
    obtain ⟨b,hb⟩ : ∃ b : Nat, f = goal ∨ ∃ n < b, f = delay n := by
      rcases sub f (by simp) with e | ⟨n,e⟩
      · exact ⟨0,Or.inl e⟩
      · exact ⟨n+1,Or.inr ⟨n,Nat.lt_succ_self _,e⟩⟩
    refine ⟨max b d,fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | m
    · exact hb.imp_right fun ⟨n,l,e⟩ => ⟨n,by omega,e⟩
    · exact (h g m).imp_right fun ⟨n,l,e⟩ => ⟨n,by omega,e⟩

theorem finite_fragment (fs : List Sentence) (sub : ∀ f ∈ fs, premises f) :
    ∃ d, ∀ f ∈ fs, (chain d).toModel.Satisfies f (Fin.last d) := by
  obtain ⟨d,h⟩ := bounded fs sub
  refine ⟨d,fun f hf => ?_⟩
  rcases h f hf with rfl | ⟨n,lt,rfl⟩
  · exact eventual _ _
  · exact (delay_iff ..).mpr lt

/-- Use an enumeration for finiteness of a predicate on sentences.
The unsatisfiable theory even has finite models for all finite fragments. -/
theorem noncompact :
    (∀ Γ : Sentence → Prop, (∃ fs : List Sentence, ∀ f, Γ f ↔ f ∈ fs) →
      (∀ f, Γ f → premises f) → ∃ q, ∃ M : FiniteCGS 1 q 1, ∃ s, Holds M.toModel s Γ) ∧
    ¬ (∃ S : Type, ∃ M : Model (Fin 1) S (Fin 1), ∃ s, Holds M s premises) := by
  constructor
  · rintro Γ ⟨fs,e⟩ sub
    obtain ⟨d,h⟩ := finite_fragment fs (fun f hf => sub f ((e f).mpr hf))
    exact ⟨d+1,chain d,Fin.last d,fun f hf => h f ((e f).mp hf)⟩
  · rintro ⟨S,M,s,h⟩
    exact no_model M s h

/-- Bridge to the existing single-formula statement of finite consistency.
No derivability relation with infinitely many premises is assumed. -/
theorem finite_consistent (fs : List Sentence) (sub : ∀ f ∈ fs, premises f) :
    FiniteSatisfiable (.conjunction 0 fs) ∧ Consistent 0 (.conjunction 0 fs) := by
  suffices h : FiniteSatisfiable (.conjunction 0 fs) from ⟨h,h.consistent 0⟩
  obtain ⟨d,h⟩ := finite_fragment fs sub
  let M := (chain d).toModel
  refine ⟨d+1,chain d,Fin.last d,?_⟩
  apply (M.propEval_satisfies _ _).mp
  apply (Formula.propEval_conjunction ..).mpr
  exact fun f hf => (M.propEval_satisfies f _).mpr (h f hf)

end ATL.Noncompactness
