import ATL.Encoding.ArrivalStackParallel

/-! No change in degree in the fifteen-tape model. Odd ticks in a
live computation are never halting, including the last pending push. -/
namespace ATL.Encoding.Listed.Forward.Physical
open Stack

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (m : Config) (n : Nat) :
    after (2*n) (install m) = install (run rule n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,after,after,double,ih,run]

theorem next (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (m : Config) :
    halted (pulse (install m)).phase = halted (install m).phase := by
  rw [pulse]
  split
  · rfl
  · rename_i h
    exact (Bool.eq_false_iff.mpr h).symm

theorem observation (m : Config) (n : Nat) :
    halted (after n (install m)).phase = true ↔ (run rule (n/2) m).cpu.mode = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [next,even,odd]; simp [halted,install]

theorem row (u b : Nat) (r : Slices.Part k p) (o : Word) (h : b+entries r.menus ≤ u) :
    let c := Tape.stream (MenuControl.items u b r)
    let m := install (boot (MenuControl.input r.menus) c (indexWidth u) (MenuControl.push r.labels.toList o))
    let t := 2*MenuControl.duration u b r
    after t m = install (terminal c (indexWidth u) k
        (MenuControl.push (Tape.render u (Wire.Pull.Header.build b) r).block.out.bits o)) ∧
    ∀ n, halted (after n m).phase = true ↔ t ≤ n := by
  obtain ⟨eq,first⟩ := exact_row u b r o h
  dsimp only
  constructor
  · rw [even,eq]
  · intro n
    rw [observation,first]
    omega

end ATL.Encoding.Listed.Forward.Physical
