import ATL.CTL.Expressiveness
import ATL.Game.Always
import ATL.Game.Until

/-! A finite serial family for the CTL obstruction in LMO08 §4.2.2.
Each level has a quiet state and a pulse. A quiet state may wait, drop
to any lower state, or (at the top only) visit its own pulse.
A pulse always returns to the quiet state at its level. -/
namespace ATL.Recurrence
open CTL
abbrev Level (n : Nat) := Fin (n+1)
abbrev State (n : Nat) := Bool × Level n
variable {n : Nat}

def edge (s t : State n) : Prop :=
  if s.1 then t = (false, s.2)
  else t.2.val ≤ s.2.val ∧ (t.1 = true → t.2.val < s.2.val ∨ s.2.val = n)

def label (s : State n) (_ : Unit) : Prop := s.1 = true

theorem wait (i : Level n) : edge (false,i) (false,i) := by simp [edge]

theorem serial (s : State n) : ∃ t, edge s t := by
  refine ⟨(false, s.2), ?_⟩
  cases s with
  | mk b i => cases b <;> simp [edge]

theorem closed {i : Level n} {s t : State n}
    (hs : edge (false,i) s) (ht : edge s t) : edge (false,i) t := by
  obtain ⟨b,j⟩ := s
  cases b <;> simp [edge] at * <;> grind

def model (n : Nat) := onePlayer (edge (n := n)) serial label

theorem model_edge : (model n).Edge = edge := onePlayer_edge ..

def EX (P : State n → Prop) (s : State n) := ∃ t, edge s t ∧ P t
def AX (P : State n → Prop) (s : State n) := ∀ t, edge s t → P t

theorem ex (P : State n → Prop) (s) :
    (model n).cpre (fun _ => True) P s ↔ EX P s := by
  rw [Game.cpre_all_iff, EX, ← model_edge]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨_, ⟨j, rfl⟩, h⟩
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    exact ⟨j, h⟩

theorem ax (P : State n → Prop) (s) :
    (model n).cpre (fun _ => False) P s ↔ AX P s := by
  rw [Game.cpre_empty_iff, AX, ← model_edge]
  constructor
  · rintro h _ ⟨j, rfl⟩
    exact h j
  · exact fun h j => h _ ⟨j, rfl⟩

theorem pulse_pre (C : Unit → Prop) (P : State n → Prop) (i : Level n) :
    (model n).cpre C P (true,i) ↔ P (false,i) := by
  have unique (j) : (model n).next (true,i) j = (false,i) := by
    have e : (model n).Edge (true,i) ((model n).next (true,i) j) := ⟨j, rfl⟩
    rw [model_edge] at e
    exact e
  constructor
  · rintro ⟨m, force⟩
    obtain ⟨j, ok⟩ := (model n).exists_completion C _ m
    exact unique j ▸ force j ok
  · intro h
    exact ⟨fun a _ => Classical.choice ((model n).actionNonempty _ a),
      fun j _ => (unique j).symm ▸ h⟩

theorem eg (P : State n → Prop) (i : Level n) :
    (model n).safe (fun _ => True) P (false,i) ↔ P (false,i) := by
  refine ⟨fun h => ((model n).safe_postfixed h).1, fun h => ?_⟩
  apply (model n).safe_of_invariant _ _ (fun s => s = (false,i)) _ _ rfl
  rintro _ rfl
  exact ⟨h, (ex ..).mpr ⟨_, wait i, rfl⟩⟩

theorem ag (P : State n → Prop) (i : Level n) :
    (model n).safe (fun _ => False) P (false,i) ↔ AX P (false,i) := by
  constructor
  · intro h t ht
    have step := (ax ..).mp ((model n).safe_postfixed h).2 t ht
    exact ((model n).safe_postfixed step).1
  · intro h
    apply (model n).safe_of_invariant _ _ (edge (false,i)) _ _ (wait i)
    exact fun s hs => ⟨h s hs, (ax ..).mpr (fun _ => closed hs)⟩

theorem au (P Q : State n → Prop) (i : Level n) :
    (model n).reachUntil (fun _ => False) P Q (false,i) ↔ Q (false,i) := by
  constructor
  · intro h
    apply (model n).reachUntil_induction _ P Q (fun s => s = (false,i) → Q s) _ h rfl
    rintro s (hit | ⟨_, keep⟩) rfl
    · exact hit
    · exact (ax ..).mp keep _ (wait i) rfl
  · exact fun h => ((model n).reachUntil_unfold _ _ _ _).mpr (.inl h)

theorem eu (P Q : State n → Prop) (i : Level n) :
    (model n).reachUntil (fun _ => True) P Q (false,i) ↔
      Q (false,i) ∨ (P (false,i) ∧ EX Q (false,i)) := by
  rw [Game.reachUntil_unfold]
  unfold Game.untilStep
  rw [ex]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t, ht, win⟩
    apply (model n).reachUntil_induction _ P Q (fun u => edge (false,i) u → EX Q (false,i)) _ win ht
    rintro s (hit | ⟨_, keep⟩) hs
    · exact ⟨s, hs, hit⟩
    · obtain ⟨v, hv, ih⟩ := (ex ..).mp keep
      exact ih (closed hs hv)
  · rintro ⟨t, ht, hit⟩
    exact ⟨t, ht, ((model n).reachUntil_unfold _ _ _ _).mpr (.inl hit)⟩

end ATL.Recurrence
