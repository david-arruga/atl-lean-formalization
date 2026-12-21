import ATL.Encoding.ArrivalEnginePhysical

/-! Exact first halt and input-size bound for the whole validated input. -/
namespace ATL.Encoding.Listed.Forward.Engine

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (m : State) (n : Nat) :
    after (2*n) (install m) = install (run n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem successor (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (m : State) :
    halted (pulse (install m)).phase = halted (install m).phase := by
  simp only [pulse,install]
  split
  · rfl
  · rename_i h
    exact (Bool.eq_false_iff.mpr h).symm

theorem observation (m : State) (n : Nat) :
    halted (after n (install m)).phase = true ↔ (run (n/2) m).pc = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [successor,even,odd]; simp [halted,install]

theorem physical (x : GameInput) :
    let m := install (boot (encodeGame x))
    let t := 2*time x
    after t m = install (target x) ∧
    (∀ n, halted (after n m).phase = true ↔ t ≤ n) ∧
    t ≤ 282*(encodeGame x).length^3 + 142*(encodeGame x).length^2 +
      150*(encodeGame x).length + 76 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [even,(execution x).1]
  · intro n
    rw [observation,(execution x).2]
    omega
  · have h := aggregate x
    unfold budget at h
    omega

end ATL.Encoding.Listed.Forward.Engine
