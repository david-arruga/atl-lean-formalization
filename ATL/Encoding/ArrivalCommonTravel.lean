import ATL.Encoding.ArrivalCommonRenamed

/-! A bound for the destination tape alone. Each tick can depend on
arbitrary other tapes. The destination starts blank at zero. A write
only affects the scanned cell and a motion crosses at most one edge. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical Complexity

inductive Travel (x : Physical.Tape) : Nat → Physical.Tape → Prop
  | refl : Travel x 0 x
  | push {n y} : Travel x n y → (c : Command) → Travel x (n+1) (move y c)

namespace Travel
variable {x y z : Physical.Tape} {m n : Nat}

theorem trans (h : Travel x m y) (k : Travel y n z) : Travel x (m+n) z := by
  induction k with
  | refl => exact h
  | push _ c ih => exact ih.push c

theorem limits (h : Travel (place []) n y) :
    y.head ≤ n ∧ ∀ j, y.cells j ≠ none → 2*j ≤ (n : Int) + y.head := by
  induction h with
  | refl => exact ⟨Int.le_refl _,fun _ hn => (hn rfl).elim⟩
  | @push n y h c ih =>
    have delta : -1 ≤ c.motion.offset ∧ c.motion.offset ≤ 1 := by
      cases c.motion <;> decide
    simp only [move,Int.natCast_succ]
    refine ⟨by omega,?_⟩
    intro j hj
    by_cases e : j = y.head
    · omega
    · rw [if_neg e] at hj
      have := ih.2 j hj
      omega

/-- Returning from the last cell, including the possibility of writing
it on the very tick that begins the return. -/
theorem round_trip {w : Word} (h : Travel (place []) n (located w 0)) :
    2*w.length ≤ n+2 := by
  cases len : w.length with
  | zero => omega
  | succ k =>
    have nz : (located w 0).cells k ≠ none := by
      rw [(origin w).2.1,List.getElem?_eq_getElem (by omega : k < w.length)]
      simp
    have e := h.limits.2 k nz
    rw [(origin w).1] at e
    omega

theorem emits {g : Bare.Game} {w : Word} (h : Travel (place []) n (located w 0))
    (ok : Minimum.Renamed g w) : cost (encode (compact g)) ≤ n + 4 := by
  have := (Minimum.renamed_minimum g).2 w ok
  have := h.round_trip
  unfold cost
  omega

theorem copy_step (a : Pair) : Travel a.dest 1 (step a).dest :=
  Travel.refl.push (rule a.pc (Physical.scan a.source) (Physical.scan a.dest)).2.2

theorem run_dest (n : Nat) (a : Pair) : Travel a.dest n (run n a).dest := by
  induction n generalizing a with
  | zero => exact .refl
  | succ n ih =>
    rw [run,Nat.add_comm n 1]
    exact (copy_step a).trans (ih _)

theorem readout (w : Word) : Travel (place []) (cost w) (located w 0) := by
  have h := run_dest (cost w) (begin w)
  rw [(first w).1] at h
  exact h

theorem tick_dest (a : System) : Travel a.tape 1 (tick a).tape := by
  have fixed : Travel a.tape 1 a.tape := by
    have h := (Travel.refl (x := a.tape)).push ⟨Physical.scan a.tape,.stay⟩
    rwa [stay] at h
  rw [tick]
  split
  · split <;> exact fixed
  · rename_i q _
    exact copy_step ⟨q,a.core.extras.hits,a.tape⟩

theorem after_dest (n : Nat) (a : System) : Travel a.tape n (after n a).tape := by
  induction n generalizing a with
  | zero => exact .refl
  | succ n ih =>
    rw [after,Nat.add_comm n 1]
    exact (tick_dest a).trans (ih _)

end Travel
end ATL.Encoding.Listed.Forward.Common.LinearOutput
