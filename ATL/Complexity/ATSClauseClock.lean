import ATL.Complexity.ATSClauseTarget

/-! MC-011. An all-word clock for the direct reduction. Access to
input bits uses lists. Renamed literals are stored by index. The
counters, positions and widths in the emitter are word-sized. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding ATSOnWords

theorem cells_length (l : List Word) : l.length ≤ cells l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [cells,List.length_cons]; omega

theorem dimensions {w : Word} {f : Form} (e : (parse w).out = some f) :
    (names f).length+f.length+1 ≤ w.length ∧ cells (names f) ≤ w.length := by
  rw [(parse_iff _ _).mp e,printed_size]
  have := cells_length (names f)
  omega

theorem packed_cost {w : Word} {f : Form} (p : 0 < f.length)
    (e : (parse w).out = some f) :
    (pack f p).cost ≤ 18*(w.length+4)^2+10 := by
  obtain ⟨a,b⟩ := dimensions e
  apply Nat.le_trans (pack_bound _ _)
  have := Nat.mul_le_mul (show f.length ≤ w.length+4 by omega)
    (show 18*cells (names f)+55 ≤ 18*(w.length+4) by omega)
  rw [Nat.mul_left_comm,Nat.pow_two] at * <;> omega

theorem emit_cost {w : Word} {f : Form} (p : 0 < f.length)
    (e : (parse w).out = some f) :
    (Emit.write (pack f p).out).cost ≤ 65536*(w.length+4)^3 := by
  have := (dimensions e).1
  apply Nat.le_trans (Emit.write_bound _)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem clock (w : Word) :
    (translate w).cost ≤ 65536*(w.length+4)^3+18*(w.length+4)^2+11*w.length+24 := by
  have h := parse_cost w
  unfold translate
  dsimp only [Emit.extra]
  split
  · have t : (Emit.write noCase).cost ≤ 65536*(w.length+4)^3 :=
      Nat.le_trans (Emit.write_bound _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    omega
  · have t : (Emit.write yesCase).cost ≤ 65536*(w.length+4)^3 :=
      Nat.le_trans (Emit.write_bound _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    omega
  · rename_i c f e
    have := emit_cost (f := c :: f) (Nat.succ_pos _) e
    have := packed_cost (f := c :: f) (Nat.succ_pos _) e
    dsimp only [Emit.extra]
    omega

theorem cubic (w : Word) : (translate w).cost ≤ 65565*(w.length+4)^3 := by
  have u := clock w
  have l : w.length+4 ≤ (w.length+4)^3 := Nat.le_self_pow (by decide) _
  have s : (w.length+4)^2 ≤ (w.length+4)^3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem all_words (w : Word) :
    let t := translate w
    Promised t.out ∧ (Pre t.out ↔ Yes w) ∧ (Holds t.out ↔ Yes w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ 65565*(w.length+4)^3 :=
  ⟨(reduction w).1,pre w,holds w,(translate w).paid,cubic w⟩

end ATL.Complexity.ATSClauses.Binary
