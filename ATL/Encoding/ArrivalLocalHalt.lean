import ATL.Encoding.ArrivalCensusRestore

/-! A local last-live configuration witnesses the exact first halt.
An outstanding tape write cannot be mistaken for completion. -/
namespace ATL.Encoding.Listed.Forward.Local
variable {Q : Type} (P : Program Q)

theorem halt {x y z : State Q} {t : Nat} (pre : run P t x = y)
    (live : P.final y.pc = false) (last : step P y = z) (endAt : P.final z.pc = true) :
    run P (t+1) x = z ∧ ∀ n, P.final (run P n x).pc = true ↔ t+1 ≤ n := by
  have g : run P (t+1) x = z := by rw [add P t,pre]; exact last
  refine ⟨g,fun n => ⟨?_,?_⟩⟩
  · intro f
    apply Classical.byContradiction
    intro late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
    rw [e,add,fixed P f] at pre
    rw [pre,live] at f
    contradiction
  · intro le
    rw [extend _ g endAt le]
    exact endAt

def stopped : Phase Q → Bool
  | .fetch q => P.final q
  | .commit .. => false

theorem successor (m : System Q) (n : Nat) :
    after P (n+1) m = pulse P (after P n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (x : State Q) :
    stopped P (pulse P (install x)).phase = P.final x.pc := by
  cases h : P.final x.pc <;> simp [pulse,install,h,stopped]

theorem observation (x : State Q) (n : Nat) :
    stopped P (after P n (install x)).phase = P.final (run P (n/2) x).pc := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [simulation]; rfl
  · rw [successor,simulation,odd]

theorem physical {x y : State Q} {t : Nat} (h : run P t x = y ∧
    ∀ n, P.final (run P n x).pc = true ↔ t ≤ n) :
    after P (2*t) (install x) = install y ∧
    ∀ n, stopped P (after P n (install x)).phase = true ↔ 2*t ≤ n := by
  constructor
  · rw [simulation,h.1]
  · intro n
    rw [observation,h.2]
    omega

end ATL.Encoding.Listed.Forward.Local
