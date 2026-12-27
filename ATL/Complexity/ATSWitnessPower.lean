import ATL.Complexity.ATSWitnessLoad

/-! Lift the unary power program, keeping the query copy, the
header marks and the incoming certificate untouched. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack
variable (k : Nat) (a : Extra) (x : Raw.Frame (k-1))

theorem core_step (h : (Setup.one k).answer x.control = none) :
    (program k).tick (core k x a) = core k ((Setup.one k).tick x) a := by
  simp only [Program.tick,program,core,h]
  apply same
  · rfl
  · intro i; rfl
  · intro i; rfl

theorem core_exit (h : (Setup.one k).answer x.control = some true) :
    (program k).tick (core k x a) = phase k .header x.stacks a := by
  simp only [Program.tick,program,core,h,if_true]
  apply same
  · rfl
  · intro i; rfl
  · intro i; rfl

theorem core_run (t : Nat) :
    (program k).Path (core k x a) t (core k ((Setup.one k).runFrom x t) a) := by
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
  | .right => List.replicate n true
  | i => s i

theorem power (q z : Word) :
    ∃ s, (program k).Path (entry k q z) (q.length+1+12*(q.length+2)^k+1)
      (phase k .header (bank s ((q.length+2)^k)) (extra z q.reverse q.length)) := by
  obtain ⟨t,h,m⟩ := Setup.single k q
  let y := (Setup.one k).run q t
  have b : bank y.stacks ((q.length+2)^k) = y.stacks := by
    funext j
    cases j <;> try rfl
    exact m.2.2.symm
  have e := core_run k (extra z q.reverse q.length) ((Setup.one k).initial q) t
  rw [Program.runFrom_initial] at e
  refine ⟨y.stacks,?_⟩
  rw [b]
  exact ((loaded k q z).trans (e.mono h)).trans
    (Program.Path.step (core_exit k _ y m.1))

end ATL.Complexity.ATSOracleTape.Witness
