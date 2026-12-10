import ATL.Model.StrategicDual
import ATL.Expressiveness.ReleaseAgreement
import ATL.Model.FiniteCGS

/-! Indexed finite CGSs for the Figure 6 separation. The sink has index zero.
Each level contributes an ordinary root, a primed root, an a-state and a b-state. -/
namespace ATL.ReleaseFamily

def number : Loc n → Fin (4*n+1)
  | .zero => 0
  | .root false i => ⟨4*i.val+1, by have := i.isLt; omega⟩
  | .root true i => ⟨4*i.val+2, by have := i.isLt; omega⟩
  | .a i => ⟨4*i.val+3, by have := i.isLt; omega⟩
  | .b i => ⟨4*i.val+4, by have := i.isLt; omega⟩

def location (s : Fin (4*n+1)) : Loc n :=
  if h : s.val = 0 then .zero else
    let i : Fin n := ⟨(s.val-1)/4, by have := s.isLt; omega⟩
    match (s.val-1)%4 with
    | 0 => .root false i
    | 1 => .root true i
    | 2 => .a i
    | _ => .b i

@[simp] theorem location_number (s : Loc n) : location (number s) = s := by
  cases s with
  | zero => rfl
  | root p i => cases p <;> simp [location, number, Nat.mul_comm] <;> apply Fin.ext <;> dsimp <;> omega
  | a i => simp [location, number, Nat.mul_comm] <;> apply Fin.ext <;> dsimp <;> omega
  | b i => simp [location, number, Nat.mul_comm] <;> apply Fin.ext <;> dsimp <;> omega

@[simp] theorem number_location (s : Fin (4*n+1)) : number (location s) = s := by
  apply Fin.ext
  unfold location
  split
  · simpa [number] using ‹s.val = 0›.symm
  · have bound := s.isLt
    dsimp only
    split <;> simp [number] <;> try omega
    rename_i z h0 h1 h2
    have rem : (s.val-1)%4 = 3 := by
      have small := Nat.mod_lt (s.val-1) (by decide : 0 < 4)
      rcases (show (s.val-1)%4 = 0 ∨ (s.val-1)%4 = 1 ∨ (s.val-1)%4 = 2 ∨ (s.val-1)%4 = 3 by omega) with a|a|a|a
      all_goals first | contradiction | assumption
    have := Nat.mod_add_div (s.val-1) 4
    omega

private def player : Bool → Fin 2 | false => 0 | true => 1
private def bit (a : Fin 2) : Bool := decide (a.val = 1)
private def letter (p : Fin 2) : Atom := if p = 0 then .a else .b

@[simp] private theorem bit_player (b : Bool) : bit (player b) = b := by cases b <;> rfl
@[simp] private theorem player_bit (a : Fin 2) : player (bit a) = a := by
  rcases a with ⟨_ | _ | v,h⟩ <;> first | rfl | omega

/-- Use the very same local action indices as in the original transition table. -/
def indexed (n : Nat) : FiniteCGS 2 (4*n+1) 2 where
  players_pos := by decide
  label s p := (model n).label (location s) (letter p)
  moveCount s a := count (location s) (bit a)
  moves_pos s a := ((model n).actionNonempty (location s) (bit a)).elim fun i => Nat.zero_lt_of_lt i.isLt
  transition s j := number ((model n).next (location s) (fun b => bit_player b ▸ j (player b)))

private abbrev Board (n : Nat) := (indexed n).toModel

/-- Interpret the indexed vocabulary in the original Figure 6 family. -/
def readFormula : Formula (Fin 2) (Fin 2) → Formula Bool Atom
  | .atom p => .atom (letter p)
  | .neg f => .neg (readFormula f)
  | .disj f g => .disj (readFormula f) (readFormula g)
  | .next C f => .next (fun b => C (player b)) (readFormula f)
  | .always C f => .always (fun b => C (player b)) (readFormula f)
  | .until C f g => .until (fun b => C (player b)) (readFormula f) (readFormula g)

private theorem pre_iff (C : Fin 2 → Prop) (s : Fin (4*n+1)) (P : Loc n → Prop) :
    (Board n).cpre C (fun u => P (location u)) s ↔
      (model n).cpre (fun b => C (player b)) P (location s) := by
  let unpack (j : (a : Fin 2) → (Board n).Action s a) (b : Bool) :
      (model n).Action (location s) b := bit_player b ▸ j (player b)
  let pack (j : (b : Bool) → (model n).Action (location s) b) (a : Fin 2) :
      (Board n).Action s a := j (bit a)
  have inv (j : (b : Bool) → (model n).Action (location s) b) : unpack (pack j) = j := by
    funext b; cases b <;> rfl
  have step (j) : location ((Board n).next s j) = (model n).next (location s) (unpack j) :=
    location_number _
  constructor
  · rintro ⟨m,force⟩
    refine ⟨fun b hb => bit_player b ▸ m (player b) hb, fun j agree => ?_⟩
    have ok : (Board n).Compatible C s m (pack j) := by
      rintro ⟨_ | _ | v,h⟩ ha
      · exact agree false ha
      · exact agree true ha
      · omega
    simpa only [step, inv] using force (pack j) ok
  · rintro ⟨m,force⟩
    refine ⟨fun a ha => m (bit a) (by simpa only [player_bit] using ha), fun j agree => ?_⟩
    change P (location ((Board n).next s j))
    rw [step]
    apply force
    intro b hb
    cases b
    · exact agree 0 hb
    · exact agree 1 hb

private theorem pre_number (C : Fin 2 → Prop) (s : Loc n) (P : Fin (4*n+1) → Prop) :
    (model n).cpre (fun b => C (player b)) (fun u => P (number u)) s ↔
      (Board n).cpre C P (number s) := by
  simpa using (pre_iff C (number s) (fun u => P (number u))).symm

section Transport
variable {A B S T : Type} {G : Game A S} {H : Game B T} {C : A → Prop} {D : B → Prop}
    (e : S → T)
    (pre : ∀ s P, G.cpre C (fun u => P (e u)) s ↔ H.cpre D P (e s))

include pre

private theorem pull_safe (P : T → Prop) (s : S) (win : H.safe D P (e s)) :
    G.safe C (fun u => P (e u)) s := by
  apply G.safe_of_invariant C _ (fun u => H.safe D P (e u)) _ s win
  intro u h
  obtain ⟨holds,keep⟩ := H.safe_postfixed h
  exact ⟨holds, (pre u _).mpr keep⟩

private theorem push_until (P Q : T → Prop) (s : S)
    (win : G.reachUntil C (fun u => P (e u)) (fun u => Q (e u)) s) :
    H.reachUntil D P Q (e s) := by
  apply G.reachUntil_induction C _ _ (fun u => H.reachUntil D P Q (e u)) _ win
  intro u step
  apply (H.reachUntil_unfold D P Q _).mpr
  exact step.imp_right fun h => ⟨h.1, (pre u _).mp h.2⟩

private theorem pull_release (P Q : T → Prop) (s : S) (win : H.release D P Q (e s)) :
    G.release C (fun u => P (e u)) (fun u => Q (e u)) s := by
  apply G.release_of_postfixed C _ _ (fun u => H.release D P Q (e u)) _ s win
  intro u h
  obtain ⟨holds,cont⟩ := H.release_postfixed h
  exact ⟨holds, cont.imp_right (pre u _).mpr⟩

end Transport

/-- Satisfaction under the explicit numbering of agents, atoms and states. -/
theorem indexed_satisfies (f : Formula (Fin 2) (Fin 2)) (s : Fin (4*n+1)) :
    (indexed n).toModel.Satisfies f s ↔ (model n).Satisfies (readFormula f) (location s) := by
  induction f generalizing s with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih s)
  | disj _ _ ih jh => exact or_congr (ih s) (jh s)
  | next C f ih =>
    rw [Model.satisfies_next_iff_cpre]
    change _ ↔ (model n).Satisfies (.next _ _) _
    rw [Model.satisfies_next_iff_cpre, ← pre_iff, funext fun u => propext (ih u)]
  | always C f ih =>
    let P := (model n).Satisfies (readFormula f)
    change (Board n).safe C _ s ↔ (model n).safe _ P (location s)
    rw [funext fun u => propext (ih u)]
    refine ⟨fun win => ?_, pull_safe location (pre_iff C) P s⟩
    simpa [P] using pull_safe number (pre_number C) (fun u => P (location u)) (location s)
      (by simpa using win)
  | «until» C f g ih jh =>
    let P := (model n).Satisfies (readFormula f)
    let Q := (model n).Satisfies (readFormula g)
    change (Board n).reachUntil C _ _ s ↔ (model n).reachUntil _ P Q (location s)
    rw [funext fun u => propext (ih u), funext fun u => propext (jh u)]
    refine ⟨push_until location (pre_iff C) P Q s, fun win => ?_⟩
    simpa using push_until number (pre_number C) (fun u => P (location u))
      (fun u => Q (location u)) (location s) (by simpa using win)

/-- Strategic weak until, with agent 0 and propositions 0 (a) and 1 (b). -/
def FiniteWins (H : FiniteCGS 2 q 2) := H.toModel.release (· = 0)
  (fun s => H.label s 1) (fun s => H.label s 0 ∨ H.label s 1)

theorem indexed_wins (s : Fin (4*n+1)) : FiniteWins (indexed n) s ↔ Wins (location s) := by
  let C := fun a : Fin 2 => a = 0
  let P := fun u : Loc n => (model n).label u .b
  let Q := fun u : Loc n => (model n).label u .a ∨ P u
  have coal : (fun b => C (player b)) = first := funext fun b => propext (by cases b <;> decide)
  change (Board n).release C (fun u => P (location u)) (fun u => Q (location u)) s ↔
    (model n).release first P Q (location s)
  rw [← coal]
  refine ⟨fun win => ?_, pull_release location (pre_iff C) P Q s⟩
  simpa using pull_release number (pre_number C) (fun u => P (location u))
    (fun u => Q (location u)) (location s) (by simpa using win)

@[simp] theorem readFormula_size (f : Formula (Fin 2) (Fin 2)) :
    (readFormula f).nodeCount = f.nodeCount := by
  induction f <;> simp_all [readFormula, Formula.nodeCount]

/-- A candidate of size m already fails at one of two states in the
indexed prefix of exactly 4m+1 states. -/
theorem finite_separating_pair (f : Formula (Fin 2) (Fin 2)) :
    ∃ s t, ((indexed f.nodeCount).toModel.Satisfies f s ↔
      (indexed f.nodeCount).toModel.Satisfies f t) ∧
      ¬ FiniteWins (indexed f.nodeCount) s ∧ FiniteWins (indexed f.nodeCount) t := by
  have pos : 0 < f.nodeCount := by cases f <;> simp [Formula.nodeCount]
  let i : Fin f.nodeCount := ⟨f.nodeCount-1, by omega⟩
  have bound : (readFormula f).nodeCount ≤ i.val+1 := by simp [i]; omega
  refine ⟨number (.root false i), number (.root true i), ?_, ?_, ?_⟩
  · simpa only [indexed_satisfies, location_number] using
      (roots_agree (readFormula f) i i false true bound bound)
  · simpa only [indexed_wins, location_number] using unprimed_loses i
  · simpa only [indexed_wins, location_number] using primed_wins i

/-- No classical ATL formula defines the release witness over all indexed
finite CGSs, already for two agents and two atomic propositions. -/
theorem finiteCGS_release_not_definable :
    ¬ ∃ f : Formula (Fin 2) (Fin 2), ∀ (q : Nat) (H : FiniteCGS 2 q 2) (s : Fin q),
      H.toModel.Satisfies f s ↔ FiniteWins H s := by
  rintro ⟨f,defines⟩
  obtain ⟨s,t,agree,loses,wins⟩ := finite_separating_pair f
  exact loses ((defines _ _ s).mp (agree.mpr ((defines _ _ t).mpr wins)))

/-- The universal strategic quantifier applied to strong until need not
have an abbreviation in original ATL. This instance is the path complement
of the Figure 6 release witness. -/
theorem finiteCGS_dualUntil_not_definable :
    ¬ ∃ f : Formula (Fin 2) (Fin 2), ∀ (q : Nat) (H : FiniteCGS 2 q 2) (s : Fin q),
      H.toModel.Satisfies f s ↔ H.toModel.Unavoidable (· = 0) s (fun path =>
        ∃ i, ¬ (H.label (path i) 0 ∨ H.label (path i) 1) ∧ ∀ j < i, ¬ H.label (path j) 1) := by
  classical
  rintro ⟨f, represents⟩
  apply finiteCGS_release_not_definable
  refine ⟨.neg f, fun q H s => ?_⟩
  change (¬ H.toModel.Satisfies f s) ↔ _
  rw [represents, H.toModel.unavoidable_iff, Classical.not_not]
  have law (path : Nat → Fin q) := Game.not_untilOn_iff_releaseOn
    (fun u => ¬ H.label u 1) (fun u => ¬ (H.label u 0 ∨ H.label u 1)) path
  simp only [Classical.not_not] at law
  simp only [law]
  rfl

end ATL.ReleaseFamily
