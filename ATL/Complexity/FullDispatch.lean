import ATL.Complexity.FullDriver

/-! Route the two temporal tags to the frozen controls. All other
instructions retain their verified Boolean and X behavior. -/
namespace ATL.Complexity.FullDispatch
open Encoding Instructions RegionPass DecisionLink FullDriver FrozenTrack TrackProduct
open RegionDispatch (Tag matchesTag classify)

variable (x : GameInput) (o : Op x.players.val x.atoms.val)
local notation "N" => List.length (encodeGame x)

abbrev fallback := lift view NextDecision.control
abbrev test (tag : Tag) := lift view (RegionDispatch.test tag)

theorem old (ok : NextDecision.allowed o = true) :
    Step fallback x o (81*(N+2)^4) := by
  intro i site w e st out room g
  obtain ⟨t,l,p⟩ := NextDecision.steps x o i site w e st out room g
  unfold NextDecision.policy at p
  rw [ok,if_pos rfl] at p
  exact ⟨t,l,liftCall empty p⟩

variable (c : Vector Bool x.players.val)
theorem safety : Step FrozenFinish.machine x (.always c) (100*(N+2)^5) := by
  intro i site w e st out room g
  cases st with
  | nil => contradiction
  | cons r st =>
    cases g
    obtain ⟨t,l,p⟩ := FrozenFinish.safetyCall x i r st c (.inr (.inl ⟨site,w,e⟩))
      (by simp at room; omega)
    exact ⟨t,Nat.le_trans l (FrozenFinish.quintic N),p⟩

theorem reachStep : Step UntilMachine.machine x (.until c) (112*(N+2)^5) := by
  intro i site w e st out room g
  cases st with
  | nil => contradiction
  | cons r st =>
    cases st with
    | nil => contradiction
    | cons t st =>
      cases g
      exact UntilMachine.call x i r st t c ⟨site,w,e⟩ (Nat.le_of_lt room)

variable {n m : Nat} (tag : Tag) (F : Machine n width) (G : Machine m width)
abbrev extend := RegionBranch.machine (test tag) F G

variable {x o tag F G} {b d : Nat}
theorem hit (eq : matchesTag tag o = true) (h : Step G x o b) (le : 6+b ≤ d) :
    Step (extend tag F G) x o d := by
  intro i site w e st out room g
  have f := classify x o tag i site w e st
  rw [eq] at f
  obtain ⟨t,l,p⟩ := h i site w e st out room g
  exact ⟨_,by omega,RegionBranch.rightCall F (liftCall empty f) p⟩

theorem miss (eq : matchesTag tag o = false) (h : Step F x o b) (le : 6+b ≤ d) :
    Step (extend tag F G) x o d := by
  intro i site w e st out room g
  have f := classify x o tag i site w e st
  rw [eq] at f
  obtain ⟨t,l,p⟩ := h i site w e st out room g
  exact ⟨_,by omega,RegionBranch.leftCall G (liftCall empty f) p⟩

abbrev inner := extend .always fallback FrozenFinish.machine
abbrev control := extend .reach inner UntilMachine.machine

variable (x)
theorem steps : Local control x (113*(N+2)^5) := by
  have a : 2^5 ≤ (N+2)^5 := Nat.pow_le_pow_left (by omega) _
  have g : (N+2)^4 ≤ (N+2)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  intro op
  cases op with
  | «until» c => exact hit (tag := .reach) rfl (reachStep x c) (by omega)
  | always c =>
    exact miss (tag := .reach) rfl
      (hit (tag := .always) (d := 101*(N+2)^5) rfl (safety x c) (by omega)) (by omega)
  | _ =>
    exact miss (tag := .reach) rfl
      (miss (tag := .always) (d := 101*(N+2)^5) rfl (old x _ rfl) (by omega)) (by omega)

end ATL.Complexity.FullDispatch
