import ATL.Encoding.GuardedFixed
import ATL.Encoding.GuardedSparseClock

/-! REP-005(2,5). An unavailable constant is rewritten to a
two-node false test but contributes no action mention. The
fixed-player bound therefore uses the original guard sizes
even on arbitrary lists of legal natural names. -/
namespace ATL.Encoding.Guarded.Sparse
open Compression Listed.Forward Listed.Wire.Pull.Project.Expand

variable {k p q K : Nat} (r : Named k p q) (a : Fin k)

private theorem substitute_mentions (b : Fin k) (v : Nat) :
    (literals a (substitute r b v).out).length ≤ (literals a (.atom b v)).length := by
  simp only [substitute]
  split <;> simp [literals]
  split <;> simp

private theorem guard_mentions (g : Guard k) :
    (literals a (rewriteGuard (substitute r) g).out).length ≤ (literals a g).length := by
  induction g with
  | atom b v => exact substitute_mentions r a b v
  | top => exact Nat.le_refl _
  | neg g ih => exact ih
  | conj g h ih jh | disj g h ih jh =>
    simp only [rewriteGuard,literals,List.length_append]
    exact Nat.add_le_add ih jh

private theorem rules_mentions (xs : Rules k q) :
    (listed a (rewriteRules (substitute r) xs).out).length ≤ (listed a xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    obtain ⟨g,_⟩ := z
    simp only [rewriteRules,listed,List.length_append]
    exact Nat.add_le_add (guard_mentions r a g) ih

theorem numbered_mentions :
    (mentions (numbered r).program a).length ≤ (mentions r.program a).length :=
  rules_mentions r a r.program.rules

variable (x : Source)

theorem tableFixed (hk : x.players.val ≤ K) :
    x.states.val + (Bare.attach (normalize (number x).out).out.explicit).game.transitionCount ≤
      (printed x)^K := by
  have h (i : Fin x.states.val) (b : Fin x.players.val) :
      (mentions ((number x).out.rows i).program b).length < formulaSize (x.rows i).program := by
    rw [at_state x i]
    exact Nat.lt_of_le_of_lt (numbered_mentions _ _) (mention_lt _ _)
  have t := tablePower (number x).out (fun i => formulaSize (x.rows i).program) h
  have q := (number x).out.states.property
  exact Nat.le_trans t.2 (Nat.pow_le_pow_right (by omega) hk)

theorem frontFixed (hk : x.players.val ≤ K) :
    reducedFront x ≤ (18*units x+44)*printed x +
      2^16*((x.players.val+x.atoms.val+2*printed x+1)^7*(printed x)^K) := by
  let b := (number x).out
  let d := x.players.val+x.atoms.val+2*printed x+1
  have j : budget b+1 ≤ d := Nat.succ_le_succ (Nat.add_le_add_left (printed_bound x) _)
  have w := frontByTable b (tableFixed x hk)
  have v := Nat.le_trans w (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left j _)))
  apply Nat.add_le_add (number_linear x)
  apply Nat.le_trans (Nat.mul_le_mul j v)
  rw [Nat.pow_succ d 6]
  exact Nat.le_of_eq (by ac_rfl)

theorem durationFixed (hk : x.players.val ≤ K) :
    Full.duration (normalize (number x).out).out.explicit ≤
      1232*(K+x.atoms.val+(K+1)*(printed x)^K)^3 :=
  durationByTable (number x).out hk (tableFixed x hk)

theorem literalFixed (hk : x.players.val ≤ K) :
    reducedFront x + Full.duration (normalize (number x).out).out.explicit ≤
      (18*units x+44)*printed x +
      2^16*((x.players.val+x.atoms.val+2*printed x+1)^7*(printed x)^K) +
      1232*(K+x.atoms.val+(K+1)*(printed x)^K)^3 :=
  Nat.add_le_add (frontFixed x hk) (durationFixed x hk)

end ATL.Encoding.Guarded.Sparse
