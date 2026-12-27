import ATL.Complexity.ATSRoundWitnessRead

/-! Enter the comparison phase with the exact required length on
the power output stack. The original packets stay on independent,
untouched tracks. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack ATSOracleTape
variable (k : Nat) (a : Extra) (x : Raw.Frame (k-1))

theorem core_step (h : (Setup.one k).answer x.control = none) :
    (front k).tick (core k x a) = core k ((Setup.one k).tick x) a := by
  simp only [Program.tick,front,core,h]
  apply same
  · rfl
  · intro i; rfl
  · intro i; rfl

theorem core_exit (h : (Setup.one k).answer x.control = some true) :
    (front k).tick (core k x a) = phase k .compare x.stacks a := by
  simp only [Program.tick,front,core,h,if_true]
  apply same
  · rfl
  · intro i; rfl
  · intro i; rfl

theorem core_run (t : Nat) :
    (front k).Path (core k x a) t (core k ((Setup.one k).runFrom x t) a) := by
  induction t with
  | zero => exact Program.Path.refl _
  | succ t ih =>
    rw [Program.runFrom]
    cases e : (Setup.one k).answer ((Setup.one k).runFrom x t).control with
    | none => exact ih.trans (Program.Path.step (core_step k a _ e))
    | some b =>
      rw [Program.tick,e]
      exact ih.mono (Nat.le_succ _)

def bank (s : Data) (n : Nat) : Data
  | .right => units n
  | i => s i

theorem power (u z v : Word) (n : Nat) :
    ∃ s, (front k).Path (core k ((Setup.one k).initial (units n)) (extra v 0 u z z))
      (12*(n+2)^k+1)
      (phase k .compare (bank s ((n+2)^k)) (extra v 0 u z z)) := by
  obtain ⟨t,h,m⟩ := Setup.single k (units n)
  have l : (units n).length = n := List.length_replicate
  let y := (Setup.one k).run (units n) t
  have b : bank y.stacks ((n+2)^k) = y.stacks := by
    funext j
    cases j <;> try rfl
    have e := m.2.2.symm
    rw [l] at e
    exact e
  have r := core_run k (extra v 0 u z z) ((Setup.one k).initial (units n)) t
  rw [Program.runFrom_initial] at r
  rw [l] at h
  refine ⟨y.stacks,?_⟩
  rw [b]
  exact (r.mono h).trans (Program.Path.step (core_exit k _ y m.1))

end ATL.Complexity.ATSRoundWitness
