import ATL.Model.ImageFinitePositional

/-! Natural clocks for the embedded games in GKR18, Definitions 3.1,
3.3 and 3.5. The verifier proposes and the falsifier responds, whichever
player controls the clock. Zero tests the right operand immediately.
The strategy constructions below work without image-finiteness. -/
namespace ATL.FiniteClock
variable {Agent S : Type} (G : Game Agent S) (A : Agent → Prop)

noncomputable section
open Classical

/-- A completion retains the proposal and supplies the complementary actions. -/
def step (s : S) (m : G.CoalitionMove A s) (r : G.CompletionMove A s) : S :=
  G.next s (r m).val

def propose (Y : S → Prop) (s : S) : G.CoalitionMove A s :=
  if h : G.cpre A Y s then h.choose else fun a _ => choice (G.actionNonempty s a)

def respond (Y : S → Prop) (s : S) : G.CompletionMove A s :=
  if h : G.dpre A (fun t => ¬ Y t) s then G.liftMove A s h.choose
  else fun m => ⟨_, (G.exists_completion A s m).choose_spec⟩

theorem step_yes {Y : S → Prop} {s : S} (h : G.cpre A Y s) (r : G.CompletionMove A s) :
    Y (step G A s (propose G A Y s) r) := by
  rw [propose, dif_pos h]
  exact h.choose_spec _ (r _).property

theorem step_no {Y : S → Prop} {s : S} (h : ¬ G.cpre A Y s) (m : G.CoalitionMove A s) :
    ¬ Y (step G A s m (respond G A Y s)) := by
  have d := (G.not_cpre_iff_dpre A Y s).mp h
  rw [respond, dif_pos d]
  change ¬ Y ((G.projectMove A s (G.liftMove A s d.choose)) m).val
  rw [G.project_liftMove]
  exact d.choose_spec m

/-- At a positive clock n+1 the tables are indexed by the remaining
number n after a possible step. An unused move is ignored on stopping. -/
structure Offer where
  stop : Nat → S → Bool
  move : Nat → (s : S) → G.CoalitionMove A s

structure Reply where
  stop : Nat → S → Bool
  move : Nat → (s : S) → G.CompletionMove A s

variable {G A}

/-- The verifier may claim the target before the falsifier tests the guard. -/
def playU (v : Offer G A) (w : Reply G A) (P T : S → Prop) : Nat → S → Prop
  | 0, s => T s
  | n+1, s =>
    if v.stop n s then T s else if w.stop n s then P s
    else playU v w P T n (step G A s (v.move n s) (w.move n s))

/-- The falsifier may test the right operand before the verifier releases. -/
def playR (v : Offer G A) (w : Reply G A) (P T : S → Prop) : Nat → S → Prop
  | 0, s => T s
  | n+1, s =>
    if w.stop n s then T s else if v.stop n s then P s
    else playR v w P T n (step G A s (v.move n s) (w.move n s))

variable (G A) (P T : S → Prop)

def releaseLayer : Nat → S → Prop
  | 0 => T
  | n+1 => fun s => T s ∧ (P s ∨ G.cpre A (releaseLayer n) s)

def offerU : Offer G A :=
  ⟨fun _ s => decide (T s), fun n => propose G A (G.untilLayer A P T n)⟩

def replyU : Reply G A :=
  ⟨fun _ s => decide (¬ P s), fun n => respond G A (G.untilLayer A P T n)⟩

def offerR : Offer G A :=
  ⟨fun _ s => decide (P s), fun n => propose G A (releaseLayer G A P T n)⟩

def replyR : Reply G A :=
  ⟨fun _ s => decide (¬ T s), fun n => respond G A (releaseLayer G A P T n)⟩

variable {G A P T} {Q U : S → Prop}

/-- Exit predicates need only preserve winning subgames. -/
theorem until_yes (p : ∀ s, P s → Q s) (t : ∀ s, T s → U s) (w : Reply G A)
    {n s} (h : G.untilLayer A P T n s) : playU (offerU G A P T) w Q U n s := by
  induction n generalizing s with
  | zero => exact t s h
  | succ n ih =>
    rw [playU]
    simp only [offerU, decide_eq_true_eq]
    split
    · exact t s ‹T s›
    · obtain ⟨guard, force⟩ := Or.resolve_left h ‹¬ T s›
      split
      · exact p s guard
      · exact ih (step_yes G A force _)

theorem until_no (p : ∀ s, ¬ P s → ¬ Q s) (t : ∀ s, ¬ T s → ¬ U s) (v : Offer G A)
    {n s} (h : ¬ G.untilLayer A P T n s) : ¬ playU v (replyU G A P T) Q U n s := by
  induction n generalizing s with
  | zero => exact t s h
  | succ n ih =>
    rw [playU]
    simp only [replyU, decide_eq_true_eq]
    split
    · exact t s (fun hit => h (.inl hit))
    · split
      · exact p s ‹¬ P s›
      · have guard := not_not.mp ‹¬ ¬ P s›
        exact ih (step_no G A (Y := G.untilLayer A P T n) (s := s)
          (fun force => h (.inr ⟨guard, force⟩)) _)

theorem release_yes (p : ∀ s, P s → Q s) (t : ∀ s, T s → U s) (w : Reply G A)
    {n s} (h : releaseLayer G A P T n s) : playR (offerR G A P T) w Q U n s := by
  induction n generalizing s with
  | zero => exact t s h
  | succ n ih =>
    rw [releaseLayer] at h
    rw [playR]
    simp only [offerR, decide_eq_true_eq]
    split
    · exact t s h.1
    · split
      · exact p s ‹P s›
      · exact ih (step_yes G A (h.2.resolve_left ‹¬ P s›) _)

theorem release_no (p : ∀ s, ¬ P s → ¬ Q s) (t : ∀ s, ¬ T s → ¬ U s) (v : Offer G A)
    {n s} (h : ¬ releaseLayer G A P T n s) : ¬ playR v (replyR G A P T) Q U n s := by
  induction n generalizing s with
  | zero => exact t s h
  | succ n ih =>
    rw [releaseLayer] at h
    rw [playR]
    simp only [replyR, decide_eq_true_eq]
    split
    · exact t s ‹¬ T s›
    · have req := not_not.mp ‹¬ ¬ T s›
      split
      · exact p s (fun rel => h ⟨req, .inl rel⟩)
      · exact ih (step_no G A (Y := releaseLayer G A P T n) (s := s)
          (fun force => h ⟨req, .inr force⟩) _)

end

/-- G is release with an impossible left exit. At a positive clock
the falsifier can stop now or demand another step. -/
theorem always_succ (T : S → Prop) (n : Nat) (s : S) :
    releaseLayer G A (fun _ => False) T (n+1) s ↔
      T s ∧ G.cpre A (releaseLayer G A (fun _ => False) T n) s := by
  simp only [releaseLayer, false_or]

/-- Every losing safety position on an image-finite game has a finite
refutation budget. The bound is local to the starting state. -/
theorem safe_iff_all_clocks (finite : G.ImageFinite) (T : S → Prop) (s : S) :
    G.safe A T s ↔ ∀ n, releaseLayer G A (fun _ => False) T n s := by
  constructor
  · intro win n
    induction n generalizing s with
    | zero => exact (G.safe_postfixed win).1
    | succ n ih =>
      exact (always_succ G A T n s).mpr
        ⟨(G.safe_postfixed win).1, G.cpre_mono A ih (G.safe_postfixed win).2⟩
  · intro allClocks
    apply Classical.byContradiction
    intro lose
    obtain ⟨n, bad⟩ := ((G.responseGame A).reachUntil_iff_exists_layer
      (G.responseGame_imageFinite finite A) _ _ _ s).mp (G.response_reach_of_not_safe A T lose)
    have good := allClocks n
    clear allClocks lose
    induction n generalizing s with
    | zero => exact bad good
    | succ n ih =>
      obtain ⟨now, force⟩ := (always_succ G A T n s).mp good
      rcases bad with miss | ⟨_, reply⟩
      · exact miss now
      · have d := (G.response_cpre_iff A _ s).mp reply
        exact (G.dpre_iff A _ s).mp d
          (G.cpre_mono A (fun _ h b => ih _ b h) force)

end ATL.FiniteClock
