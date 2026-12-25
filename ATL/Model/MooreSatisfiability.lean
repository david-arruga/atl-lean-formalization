import ATL.Model.Moore
import ATL.Completeness.FiniteModel
import ATL.Satisfiability.Support

/-! GS09, Definitions 2.2, 2.13–2.15 and 6.2, Theorem 6.4.
Both classes use the same numbered players. A point witnesses nonemptiness
of the carrier. Only the constructed witness needs uniform menus. -/
namespace ATL.Model.Moore

variable {n : Nat} {S Atom : Type}

/-- Transition data on a possibly infinite carrier with one positive
finite action count per state and agent. -/
structure Frame (n : Nat) (S : Type) where
  count : S → Fin n → Nat
  positive : ∀ s a, 0 < count s a
  next : (s : S) → ((a : Fin n) → Fin (count s a)) → S

def Frame.model (F : Frame n S) (V : S → Atom → Prop) : Model (Fin n) S Atom where
  Action s a := Fin (F.count s a)
  actionNonempty s a := ⟨⟨0, F.positive s a⟩⟩
  next := F.next
  label := V

/-- All tuples are states, even tuples unreachable from the chosen point. -/
abbrev States (L : Fin n → Type) := (a : Fin n) → L a

variable {L : Fin n → Type}

/-- Fix the coordinate functions before quantifying over profiles.
A menu and a coordinate update may observe the entire present state. -/
def Local (F : Frame n (States L)) : Prop :=
  ∃ step : (s : States L) → (a : Fin n) → Fin (F.count s a) → L a,
    ∀ s j a, F.next s j a = step s a (j a)

/-- Equal own actions force equal next coordinates. Conversely, extend
each individual action by zero elsewhere to recover the functions. -/
theorem local_iff_agreement (F : Frame n (States L)) :
    Local F ↔ ∀ s (j k : (a : Fin n) → Fin (F.count s a)) a,
      j a = k a → F.next s j a = F.next s k a := by
  constructor
  · rintro ⟨step, eq⟩ s j k a h
    rw [eq s j a, eq s k a, h]
  · intro agree
    let extend := fun (s : States L) (a : Fin n) (u : Fin (F.count s a)) (b : Fin n) =>
      if h : a = b then h ▸ u else (⟨0, F.positive s b⟩ : Fin (F.count s b))
    refine ⟨fun s a u => F.next s (extend s a u) a, fun s j a => ?_⟩
    apply agree
    simp [extend]

/-- Pointed satisfiability in an arbitrary GS09 concurrent game frame. -/
def ConcurrentSat (_players : 0 < n) (f : Formula (Fin n) Atom) : Prop :=
  ∃ (S : Type) (F : Frame n S) (V : S → Atom → Prop) (s : S),
    (F.model V).Satisfies f s

/-- Pointed satisfiability with arbitrary local state types and local control. -/
def MooreSat (_players : 0 < n) (f : Formula (Fin n) Atom) : Prop :=
  ∃ (L : Fin n → Type) (F : Frame n (States L)) (_ : Local F)
    (V : States L → Atom → Prop) (s : States L), (F.model V).Satisfies f s

variable {players : 0 < n} {f : Formula (Fin n) Atom}

/-- Forget only the product presentation and its locality certificate. -/
theorem concurrent_of_moore (h : MooreSat players f) : ConcurrentSat players f := by
  obtain ⟨L, F, _, V, s, hs⟩ := h
  exact ⟨States L, F, V, s, hs⟩

open FinalTree FinalTree.Folded NormalForm NormalForm.ExtendedClosure

/-- Even a pointed model with unrestricted action types admits a Moore
witness. Folding supplies a uniform positive finite menu. -/
theorem moore_of_satisfies (players : 0 < n) (M : Model (Fin n) S Atom)
    {s : S} (h : M.Satisfies f s) : MooreSat players f := by
  obtain ⟨t, ht⟩ := finite_model_of_satisfies f.baseAtom M h
  let a : Fin n := ⟨0, players⟩
  let u : Fin (moveBound f.normalize) := ⟨0, hk f.normalize⟩
  let d := transition (p := f.baseAtom) (x := f.normalize)
  let v := valuation (p := f.baseAtom) (x := f.normalize)
  let L := fun _ : Fin n => Memory (Fin (stateCount f.baseAtom f.normalize))
    (Fin (moveBound f.normalize))
  let F : Frame n (States L) :=
    ⟨fun _ _ => moveBound f.normalize, fun _ _ => hk f.normalize, update a u d⟩
  exact ⟨L, F, ⟨fun x _ => localStep a u d x, fun _ _ _ => rfl⟩,
    v ∘ read a u d, initial t, (truth a u d v (initial t) f).mp ht⟩

theorem moore_of_concurrent (h : ConcurrentSat players f) : MooreSat players f := by
  obtain ⟨_, F, V, _, hs⟩ := h
  exact moore_of_satisfies players (F.model V) hs

/-- GS09 Theorem 6.4, for each fixed nonempty signature. -/
theorem concurrent_iff_moore (players : 0 < n) (f : Formula (Fin n) Atom) :
    ConcurrentSat players f ↔ MooreSat players f :=
  ⟨moore_of_concurrent, concurrent_of_moore⟩

variable {A : Type}

/-- GS09 Definition 2.23. Only names occurring in annotations need
distinct images. The chosen signature may contain additional players. -/
def GeneralConcurrentSat (g : Formula A Atom) : Prop :=
  ∃ (k : Nat) (hk : 0 < k) (i : A → Fin k),
    g.Faithful i ∧ ConcurrentSat hk (g.renamePlayers i)

def GeneralMooreSat (g : Formula A Atom) : Prop :=
  ∃ (k : Nat) (hk : 0 < k) (i : A → Fin k),
    g.Faithful i ∧ MooreSat hk (g.renamePlayers i)

/-- The existential reading preserves the very same assignment in both directions. -/
theorem general_iff_moore (g : Formula A Atom) :
    GeneralConcurrentSat g ↔ GeneralMooreSat g := by
  simp only [GeneralConcurrentSat, GeneralMooreSat, concurrent_iff_moore]

/-- Compatibility with the library's finite-table general satisfiability
predicate when the observable vocabulary is numbered. -/
theorem generallySatisfiable_iff_moore {p : Nat} (g : Formula A (Fin p)) :
    g.GenerallySatisfiable ↔ GeneralMooreSat g := by
  constructor
  · rintro ⟨k, i, faithful, _, F, s, h⟩
    exact ⟨k, F.players_pos, i, faithful, moore_of_satisfies F.players_pos F.toModel h⟩
  · rintro ⟨k, hk, i, faithful, _, F, _, V, s, h⟩
    exact ⟨k, i, faithful, finiteSatisfiable_of_satisfies hk g.baseAtom (F.model V) h⟩

end ATL.Model.Moore
