import ATL.Complexity.DoubleSweepPath

/-! Exact cost from the raw input, including a possible immediate halt.
The width before sweep i is the original length plus i. -/
namespace ATL.Complexity.DoubleSweep
open TapeView TickPath
variable {Q X Y : Type} {q x y : Nat}
variable (P : Program Q X Y) (C : Codes Q X Y q x y)

inductive First : Q → List X → Nat → Bool → Prop
  | stop {p xs b} (halt : P.answer p = some b) : First p xs 0 b
  | more {p xs d b} (live : P.answer p = none)
      (rest : First (step P p xs).1 (step P p xs).2 d b) : First p xs (d+1) b

def cost (m d : Nat) := d * (2*m+d+1)

theorem cost_succ (m d : Nat) :
    cost m (d+1) = 2*(m+1) + cost (m+1) d := by
  unfold cost
  grind

theorem path {p xs d b} (h : First P p xs d b) :
    ∃ z, Path (machine P C) (ready C p xs) (cost xs.length d) z ∧
      (machine P C).answer z.control = some b := by
  induction h with
  | @stop p xs b halt =>
    rw [cost,Nat.zero_mul]
    refine ⟨_,.refl _,?_⟩
    change (machine P C).answer ((phases C).encode (out true p)) = _
    rw [live]
    exact halt
  | @more p xs d b ok rest ih =>
    obtain ⟨z,r,halt⟩ := ih
    rw [length] at r
    rw [cost_succ]
    exact ⟨z,join (stored P C p xs ok) r,halt⟩

theorem first_halt {w : List Bool} {d b}
    (h : First P P.start (w.map P.input) d b) :
    (machine P C).FirstHalt w (cost w.length d) b := by
  cases h with
  | stop halt =>
    rw [cost,Nat.zero_mul,Machine.firstHalt_zero]
    change (machine P C).answer ((phases C).encode (out true P.start)) = _
    rw [live]
    exact halt
  | more ok rest =>
    obtain ⟨z,r,halt⟩ := path P C rest
    rw [length,List.length_map] at r
    rw [cost_succ]
    exact (TickPath.halt (join (initial P C w ok) r) halt).1

theorem bound {m d k : Nat} (h : d ≤ (m+2)^k) :
    cost m d ≤ 4 * (m+2)^(k+(k+1)) := by
  have a : (m+2)^k ≤ (m+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : m+2 ≤ (m+2)^(k+1) := by
    simpa using Nat.pow_le_pow_right (n := m+2) (by omega) (show 1 ≤ k+1 by omega)
  rw [Nat.pow_add (m+2) k (k+1),← Nat.mul_assoc,Nat.mul_comm 4, Nat.mul_assoc]
  exact Nat.mul_le_mul h (by omega)

theorem membership (L : Language) (k : Nat)
    (dec : ∀ w : List Bool, ∃ d ≤ (w.length+2)^k, ∃ b,
      First P P.start (w.map P.input) d b ∧ (b = true ↔ L w))
    (codes : Codes Q X Y q x y) : InP L := by
  apply InP.of_bound (T := fun m => 4*(m+2)^(k+(k+1))) _ 4 (k+(k+1)) (fun _ => Nat.le_refl _)
  refine ⟨_,_,machine P codes,fun w => ?_⟩
  obtain ⟨d,h,b,r,ok⟩ := dec w
  exact ⟨_,bound h,b,first_halt P codes r,ok⟩

end ATL.Complexity.DoubleSweep
