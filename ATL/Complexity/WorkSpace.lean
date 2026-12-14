import ATL.Complexity.Transducer
import ATL.Complexity.Decision

/-! Space counts every distinct work position visited up to and including
the current configuration. The initial blank cell costs one unit. -/
namespace ATL.Complexity

namespace Transducer
variable {n a : Nat} (M : Transducer n a) {w : List Bool}

def space (w : List Bool) : Nat → Nat
  | 0 => 1
  | t+1 => max (space w t) ((M.run w (t+1)).head + 1)

theorem space_mono {s t : Nat} (le : s ≤ t) : M.space w s ≤ M.space w t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [space]; exact Nat.le_trans ih (Nat.le_max_left ..)

theorem head_lt (w : List Bool) (t : Nat) : (M.run w t).head < M.space w t := by
  cases t with
  | zero => exact Nat.zero_lt_one
  | succ t => rw [space]; exact Nat.le_max_right ..

theorem head_step (w : List Bool) (t : Nat) :
    (M.run w (t+1)).head ≤ (M.run w t).head + 1 := by
  rw [run]
  unfold tick
  split
  · exact Nat.le_succ _
  · dsimp
    generalize (M.transition _ _ _).workMove = d
    cases d <;> simp [move] <;> omega

/-- A nearest-neighbour head cannot skip an intermediate cell. -/
theorem visited_iff (w : List Bool) (t j : Nat) :
    j < M.space w t ↔ ∃ s ≤ t, (M.run w s).head = j := by
  constructor
  · induction t with
    | zero =>
      intro h
      rw [space] at h
      exact ⟨0,Nat.le_refl _,show 0 = j by omega⟩
    | succ t ih =>
      intro h
      by_cases was : j < M.space w t
      · obtain ⟨s,le,e⟩ := ih was
        exact ⟨s,Nat.le.step le,e⟩
      · rw [space] at h
        have := M.head_step w t
        have := M.head_lt w t
        exact ⟨t+1,Nat.le_refl _,by omega⟩
  · rintro ⟨s,le,rfl⟩
    exact Nat.lt_of_lt_of_le (M.head_lt w s) (M.space_mono le)

theorem blank_outside (w : List Bool) (t j : Nat) (h : M.space w t ≤ j) :
    (M.run w t).tape j = .blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := Nat.le_trans (M.space_mono (Nat.le_succ t)) h
    have ne : j ≠ (M.run w t).head := Nat.ne_of_gt (Nat.lt_of_lt_of_le (M.head_lt w t) prev)
    rw [run]
    unfold tick
    split <;> simp [ne,ih prev]

/-- A total function computed within a uniform work-space budget. -/
def Computes (f : List Bool → List Bool) (S : Nat → Nat) : Prop :=
  ∀ w, ∃ t, M.FirstHalt w t ∧ M.space w t ≤ S w.length ∧ M.output w t = f w

theorem Computes.unique {M : Transducer n a} {f g : List Bool → List Bool} {S T : Nat → Nat}
    (h : M.Computes f S) (k : M.Computes g T) : f = g := by
  funext w
  obtain ⟨t,ht,_,out⟩ := h w
  obtain ⟨s,hs,_,out'⟩ := k w
  rw [← out,← out',M.firstHalt_unique ht hs]

end Transducer

def LogSpaceMap (f : List Bool → List Bool) : Prop :=
  ∃ n a, ∃ M : Transducer n a, ∃ c : Nat,
    M.Computes f (fun m => c * (m+2).log2)

def LogSpaceReduces (L K : Language) : Prop :=
  ∃ f, LogSpaceMap f ∧ ∀ w, K (f w) ↔ L w

def PHard (K : Language) : Prop := ∀ L, InP L → LogSpaceReduces L K

end ATL.Complexity
