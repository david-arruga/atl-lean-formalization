import ATL.Satisfiability.HintikkaFixed

/-! E1 once, then E3 followed by E2 for each eventuality of the E1
survivors (GS09 pp. 27–28). With an empty agenda run E2 alone. Each E2
pass deletes all currently unsupported vertices simultaneously. -/
namespace ATL.Hintikka.Tableau
open Form Board
variable {n : Nat} {P : Type} {f : F n P} {p : P}

def eventOf : F n P → Option (Event n P)
  | «until» C a b => some (.reach C a b)
  | neg (always C a) => some (.fail C a)
  | _ => none

namespace Orders
variable (O : Orders f p)

def occurs (e : Event n P) := ∃ s, O.first s ∧ s.val e.formula

def Agenda (l : List (Event n P)) := l.Nodup ∧ ∀ e, e ∈ l ↔ O.occurs e

theorem agenda_exists :
    ∃ l, O.Agenda l ∧ l.length ≤ 11 * size f + 9 := by
  let t := (vocabulary f p).filterMap eventOf
  have cov (e : Event n P) (h : O.occurs e) : e ∈ t := by
    obtain ⟨s,_,d⟩ := h
    exact List.mem_filterMap.mpr ⟨e.formula,bounded s.property _ d,by cases e <;> rfl⟩
  obtain ⟨l,d,m,b⟩ := enumerate O.occurs t cov
  exact ⟨l,⟨d,m⟩,Nat.le_trans b (Nat.le_trans (List.length_filterMap_le ..) (bound_length f p))⟩

def pass : List (Event n P) → PoolOf f p → PoolOf f p
  | [], A => A
  | e :: l, A => pass l (O.e2 (O.e3 e A))

def sweep (l : List (Event n P)) (A : PoolOf f p) : PoolOf f p :=
  match l with
  | [] => O.e2 A
  | e :: r => O.pass (e :: r) A

def stages (l : List (Event n P)) := Rounds.iter (O.sweep l) O.first
def final (l : List (Event n P)) := O.stages l (capacity f)

theorem pass_sub (l : List (Event n P)) (A : PoolOf f p) (s : Node f p) :
    O.pass l A s → A s := by
  induction l generalizing A with
  | nil => exact id
  | cons e l ih => exact fun h => (ih (O.e2 (O.e3 e A)) h).1.1

theorem sweep_sub (l : List (Event n P)) (A : PoolOf f p) (s : Node f p) :
    O.sweep l A s → A s := by
  cases l with
  | nil => exact And.left
  | cons e l => exact O.pass_sub _ A s

theorem stage_sub (l : List (Event n P)) (k : Nat) (s : Node f p) :
    O.stages l k s → O.first s := by
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => ih (O.sweep_sub l (O.stages l k) s h)

theorem termination (l : List (Event n P)) : O.sweep l (O.final l) = O.final l := by
  obtain ⟨xs,b,c⟩ := nodes f p
  exact (Rounds.stable xs c (O.stages l) (fun _ _ h => congrArg (O.sweep l) h)
    (fun _ => O.sweep_sub l _) _ b).symm

theorem stopped (l : List (Event n P)) (k : Nat)
    (h : O.sweep l (O.stages l k) = O.stages l k) : O.stages l k = O.final l := by
  have nx : ∀ i j, O.stages l i = O.stages l j → O.stages l (i+1) = O.stages l (j+1) :=
    fun _ _ e => congrArg (O.sweep l) e
  rcases Nat.le_total k (capacity f) with le|le
  · exact Rounds.constant nx h.symm le
  · exact (Rounds.constant nx (O.termination l).symm le).symm

variable {O} {l : List (Event n P)} {A : PoolOf f p}

theorem split_pass {e : Event n P} (fix : O.pass (e :: l) A = A) :
    O.e3 e A = A ∧ O.e2 A = A ∧ O.pass l A = A := by
  have keep (s : Node f p) (a : A s) : O.e2 (O.e3 e A) s :=
    O.pass_sub l _ s (show O.pass (e :: l) A s from fix.symm ▸ a)
  have he : O.e3 e A = A := funext fun s =>
    propext ⟨And.left,fun a => (keep s a).1⟩
  have ht : O.e2 A = A := funext fun s =>
    propext ⟨And.left,fun a => he ▸ keep s a⟩
  rw [pass,he,ht] at fix
  exact ⟨he,ht,fix⟩

theorem fixed_e3 (fix : O.pass l A = A) : ∀ e ∈ l, O.e3 e A = A := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h,_,k⟩ := split_pass fix
    intro g m
    rcases List.mem_cons.mp m with rfl|a
    · exact h
    · exact ih k g a

theorem fixed_tests (fix : O.sweep l A = A) :
    O.e2 A = A ∧ ∀ e ∈ l, O.e3 e A = A := by
  cases l with
  | nil => exact ⟨fix,by simp⟩
  | cons e l =>
    change O.pass (e :: l) A = A at fix
    exact ⟨(split_pass fix).2.1,fixed_e3 fix⟩

theorem stable_final (O : Orders f p) (l : List (Event n P)) : O.Stable (O.final l) := by
  refine ⟨O.stage_sub l _,fun s a => ?_⟩
  have h := (fixed_tests (O.termination l)).1
  exact (show O.e2 (O.final l) s from h.symm ▸ a).2

theorem finished (agenda : O.Agenda l) : (O.stable_final l).live.board.Finished := by
  let h := O.stable_final l
  intro s g d
  obtain ⟨e,rfl⟩ := Event.of_pending d
  have occ : s.val e.formula := ((e.pending _).mp d).1
  have a : O.final l (h.node s) := s.property.choose_spec
  have m := (agenda.2 e).mpr ⟨h.node s,h.initial _ a,occ⟩
  have z := (fixed_tests (O.termination l)).2 e m
  have keep : O.e3 e (O.final l) (h.node s) := z.symm ▸ a
  exact (h.terminal_iff e s occ).mp (keep.2 occ)

def IsOpen (O : Orders f p) (l : List (Event n P)) := ∃ s, O.final l s ∧ s.val f

theorem live_open (agenda : O.Agenda l) (root : O.IsOpen l) : (O.stable_final l).live.Open := by
  obtain ⟨s,a,b⟩ := root
  exact ⟨finished agenda,s.val,⟨s.property,a⟩,b⟩

theorem open_model (agenda : O.Agenda l) (root : O.IsOpen l) :
    ∃ (M : Model (Fin n) (O.stable_final l).live.Carrier P) (s : (O.stable_final l).live.Carrier),
      (∀ z a, ∃ d : Nat, 0 < d ∧ M.Action z a = Fin d) ∧
      M.SatisfiesPositional (core f) s :=
  (O.stable_final l).live.extraction (finished agenda) (live_open agenda root).2

theorem literal_closed {q : Bool} (T : Orders Minimality.seed q) {jobs : List (Event 1 Bool)}
    (agenda : T.Agenda jobs) : ¬ T.IsOpen jobs :=
  fun root => Live.no_open q _ (live_open agenda root)

end Orders
end ATL.Hintikka.Tableau
