import ATL.Expressiveness.RecurrenceAgreement

/-! The two path objectives and their opposite quantifiers. -/
namespace ATL.Recurrence
open CTL
variable {S : Type} {n : Nat}

def Often (P : S → Prop) (v : Nat → S) := ∀ i, ∃ j, i ≤ j ∧ P (v j)
def EventuallyAlways (P : S → Prop) (v : Nat → S) := ∃ i, ∀ j, i ≤ j → P (v j)

theorem path_dual (P : S → Prop) (v : Nat → S) :
    EventuallyAlways (fun t => ¬ P t) v ↔ ¬ Often P v := by
  constructor
  · rintro ⟨i, tail⟩ h
    obtain ⟨j, ge, hit⟩ := h i
    exact tail j ge hit
  · intro no
    obtain ⟨i, fails⟩ := Classical.not_forall.mp no
    exact ⟨i, fun j ge hit => fails ⟨j, ge, hit⟩⟩

def EGF (R : S → S → Prop) (P : S → Prop) (s : S) :=
  ∃ v, PathFrom R s v ∧ Often P v

def AFG (R : S → S → Prop) (P : S → Prop) (s : S) :=
  ∀ v, PathFrom R s v → EventuallyAlways P v

theorem graph_dual (R : S → S → Prop) (P : S → Prop) (s : S) :
    AFG R (fun t => ¬ P t) s ↔ ¬ EGF R P s := by
  constructor
  · rintro h ⟨v, path, win⟩
    exact (path_dual P v).mp (h v path) win
  · exact fun h v path => (path_dual P v).mpr fun win => h ⟨v, path, win⟩

def pulse (s : State n) := label s ()
def top (n : Nat) : Level n := ⟨n, Nat.lt_succ_self _⟩

theorem top_often (n : Nat) : EGF edge pulse (false, top n) := by
  let v : Nat → State n := fun i => (decide (i % 2 = 1), top n)
  refine ⟨v, ⟨rfl, ?_⟩, ?_⟩
  · intro i
    by_cases h : i % 2 = 1
    · have h' : (i+1) % 2 ≠ 1 := by omega
      simp [v, edge, h, h']
    · simp [v, edge, h, top]
  · intro i
    exact ⟨2*i+1, by omega, by simp [v, pulse, label]⟩

theorem rank_nonincreasing {s t : State n} (e : edge s t) : t.2.val ≤ s.2.val := by
  unfold edge at e
  split at e
  · subst t; exact Nat.le_refl _
  · exact e.1

theorem rank_drop {s t : State n} (e : edge s t) (below : s.2.val < n) (hit : pulse t) :
    t.2.val < s.2.val := by
  unfold edge at e
  split at e
  · subst t; contradiction
  · exact (e.2 hit).resolve_right (Nat.ne_of_lt below)

theorem below_stops {s : State n} (below : s.2.val < n) : ¬ EGF edge pulse s := by
  rintro ⟨v, path, often⟩
  have bound (i j : Nat) (le : i ≤ j) : (v j).2.val ≤ (v i).2.val := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (rank_nonincreasing (path.2 _)) ih
  have drop (i : Nat) : ∃ j, (v j).2.val < (v i).2.val := by
    obtain ⟨j, later, hit⟩ := often (i+1)
    cases j with
    | zero => omega
    | succ j =>
      have low := Nat.le_trans (bound 0 j (Nat.zero_le _)) (Nat.le_refl _)
      rw [path.1] at low
      exact ⟨j+1, Nat.lt_of_lt_of_le (rank_drop (path.2 j) (Nat.lt_of_le_of_lt low below) hit)
        (bound i j (by omega))⟩
  have impossible (k : Nat) : ∀ i, (v i).2.val ≤ k → False := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨_, lt⟩ := drop i
      omega
    | succ k ih =>
      intro i hi
      obtain ⟨j, lt⟩ := drop i
      exact ih j (by omega)
  exact impossible _ 0 (Nat.le_refl _)

def lower (m : Nat) : State (m+1) := (false, ⟨m, by omega⟩)
def upper (m : Nat) : State (m+1) := (false, top (m+1))

theorem ctl_pair (f : CTL.Formula Unit) :
    let m := (f.toATL (Agent := Unit)).nodeCount
    (f.Satisfies edge label (lower m) ↔ f.Satisfies edge label (upper m)) ∧
    ¬ EGF edge pulse (lower m) ∧ EGF edge pulse (upper m) ∧
    AFG edge (fun s => ¬ pulse s) (lower m) ∧ ¬ AFG edge (fun s => ¬ pulse s) (upper m) := by
  let m := (f.toATL (Agent := Unit)).nodeCount
  have lo : ¬ EGF edge pulse (lower m) := below_stops (Nat.lt_succ_self _)
  have hi : EGF edge pulse (upper m) := top_often _
  refine ⟨?_, lo, hi, (graph_dual ..).mpr lo, fun h => (graph_dual ..).mp h hi⟩
  rw [← onePlayer_satisfies edge serial label f]
  exact agreement (n := m+1) f.toATL false (lower m).2 (top (m+1)) (Nat.le_refl _) (Nat.le_succ _)

end ATL.Recurrence
