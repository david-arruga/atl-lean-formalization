import ATL.Complexity.ATSStackOracleInterior
import ATL.Complexity.ATSStackSimulation

/-! Simulate one deterministic sweep after the physical dispatch.
The result includes silence on every internal tick, not only agreement
of the buffers at the two ends of the interval. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {Q K A I : Type} [Listing Q] [Listing K] [Listing A] [Listing I]
  {P : Table Q K A} {O : Word → Bool} {R : Program I K A}
  {w v : Word} {x : Int} {t u l : Nat} {s : ATSStack.State I K A}
  {q : Q} {es : Edits K A} {j : I}

theorem sweep_prefix (e : R.input = P.input) (a : R.Ready w t x s l)
    (live : R.answer s.control = none)
    (cmd : R.instruction s.control (tops s.stacks) = (j,es))
    (start : ATSOracleTape.run (compile P) O w u =
      place (R.compile.run w t) (armed q es) v)
    (d : Nat) (pos : 0 < d) (le : d ≤ 2*l+3) :
    ATSOracleTape.run (compile P) O w (u+d) = lift (R.compile.run w (t+d)) q v ∧
      ∀ i < d, request P (ATSOracleTape.run (compile P) O w (u+i)) = none := by
  induction d with
  | zero => omega
  | succ d ih =>
    have step : ATSOracleTape.tick (compile P) O (ATSOracleTape.run (compile P) O w (u+d)) =
          lift (R.compile.tick (R.compile.run w (t+d))) q v ∧
        request P (ATSOracleTape.run (compile P) O w (u+d)) = none := by
      by_cases zero : d = 0
      · subst d
        rw [Nat.add_zero,Nat.add_zero,start]
        have top := a.valid 0 a.pos
        simp only [Int.ofNat_zero,Int.add_zero] at top
        apply armed_step P O R e q v _ s.control j es a.control live
        rw [a.head,top,← tops_eq,cmd]
      rw [(ih (by omega) (by omega)).1]
      exact internal_step P O R e _ _ _ (interior a live d (by omega) (by omega))
    constructor
    · rw [Nat.add_succ,Nat.add_succ,ATSOracleTape.run,Machine.run]
      exact step.1
    · intro i hi
      by_cases h : i = d
      · subst i; exact step.2
      exact (ih (by omega) (by omega)).2 i (by omega)

theorem sweep (e : R.input = P.input) (a : R.Ready w t x s l)
    (live : R.answer s.control = none)
    (cmd : R.instruction s.control (tops s.stacks) = (j,es))
    (start : ATSOracleTape.run (compile P) O w u =
      place (R.compile.run w t) (armed q es) v) :
    ATSOracleTape.run (compile P) O w (u+(2*l+3)) =
      place (R.compile.run w (t+(2*l+3))) (ready q) v ∧
      ∀ i < 2*l+3, request P (ATSOracleTape.run (compile P) O w (u+i)) = none := by
  obtain ⟨step,silent⟩ := sweep_prefix e a live cmd start (2*l+3) (by omega) (by omega)
  rw [step,lift,(a.advance live).control,read_code]
  exact ⟨rfl,silent⟩

end ATL.Complexity.ATSStack.Oracle
