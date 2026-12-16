import ATL.Complexity.WorkSimulation

/-! No final mark load needs an assumption on uninitialised storage.
During seeding only the suffix already cleared is constrained. -/
namespace ATL.Complexity.WorkCanonical
open WordPath IndexMemory IndexBuild CounterKernel

def lower : PC → Nat
  | .init i => i
  | _ => 0

def Good (n : Nat) (s : State) :=
  ∀ j, lower s.pc ≤ j → j < n → s.w.seen j ≤ 1

variable {n : Nat} (g : Store) (o t : Fin n → Bool)

theorem step (s : State) (h : Good n s) : Good n (tick g o t s) := by
  obtain ⟨pc,w⟩ := s
  intro j l lt
  cases pc with
  | done => exact h j l lt
  | init i =>
    cases i with
    | zero => exact h j l lt
    | succ i =>
      change i ≤ j at l
      change put w.seen i 0 j ≤ 1
      by_cases e : j = i
      · simp [put,e]
      · rw [put,if_neg e]
        exact h j (show i+1 ≤ j by omega) lt
  | pop b =>
    cases b with
    | zero => exact h j l lt
    | succ b =>
      have k := h j (Nat.zero_le _) lt
      simp only [tick]
      split
      · simp only [declare,put]
        split
        · exact Nat.le_refl _
        · exact k
      · exact k
  | sendRow ptr slot size =>
    cases ptr <;> exact h j (Nat.zero_le _) lt

theorem final {B d : Nat} {s y : State} (p : Path (machine g o t) B s d y)
    (h : Good n s) : Good n y := by
  induction p with
  | refl => exact h
  | step _ _ _ ih => exact ih (step g o t _ h)

end ATL.Complexity.WorkCanonical
