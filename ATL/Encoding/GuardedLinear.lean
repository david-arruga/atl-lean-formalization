import ATL.Encoding.GuardedWriter
import ATL.Encoding.GuardedTranslation
import ATL.Encoding.ListedProjectExpandUniform

/-! REP-005(5). Use the profile count *after* renumbering to
bound enumeration. The quartic allowance for normalizing menus is
now a polynomial factor outside the exponential. All clocks and
tariffs are unchanged. -/
namespace ATL.Encoding.Guarded.Compression
open Listed.Forward Listed.Wire.Pull.Project.Expand

variable (x : Input)

/-- The only exponential factor here comes from the profiles of
the renumbered rows. This includes the positional access charge. -/
theorem frontFactored :
    front x ≤ 2^17*((budget x+1)^6*2^Boundary.implicitSize x) := by
  let d := budget x+1
  let s := Boundary.implicitSize x
  let y := (normalize x).out
  have ds : y.players.val+y.atoms.val+y.states.val+1 ≤ d := by
    change x.players.val+x.atoms.val+x.states.val+1 ≤ budget x+1
    unfold budget Boundary.implicitSize
    omega
  have c : x.players.val+x.atoms.val+(normalize x).cost ≤ 420*d^4 := normalize_cost x
  have h : y.units+1 ≤ 421*d^4 := by
    have := Nat.le_trans (charges x) c
    have : 0 < d^4 := Nat.pow_pos (Nat.succ_pos _)
    change (normalize x).out.units+1 ≤ _
    omega
  have m : (Bare.attach y.explicit).game.transitionCount+1 ≤ 2*2^s := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (explicit x).2.2.1 Nat.one_le_two_pow
  have w : d*y.write.cost ≤ (128*421*2)*(d^6*2^s) := by
    have e := Nat.le_trans y.write_affine
      (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.mul_le_mul ds h)) m)
    apply Nat.le_trans (Nat.mul_le_mul_left d e)
    rw [Nat.pow_succ d 5,Nat.pow_succ d 4]
    exact Nat.le_of_eq (by ac_rfl)
  have f : d^4 ≤ d^6*2^s :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 4 ≤ 6))
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s))
  change (normalize x).cost+d*y.write.cost ≤ 131072*(d^6*2^s)
  omega

/-- The factor 2^(3S) comes from the cubic bound on the physical
writer, including expansion of the dictionary. -/
theorem durationFactored :
    Full.duration (normalize x).out.explicit ≤
      2^14*((budget x+1)^3*2^(3*Boundary.implicitSize x)) := by
  let d := budget x+1
  let s := Boundary.implicitSize x
  let y := (normalize x).out
  let m := (Bare.attach y.explicit).game.transitionCount
  have u : x.players.val+x.atoms.val+x.states.val ≤ budget x := by
    unfold budget Boundary.implicitSize
    omega
  have c : Full.coordinates y.explicit ≤ 2*(d*2^s) := by
    have a : x.players.val+x.atoms.val+x.states.val ≤ d*2^s :=
      Nat.le_trans (Nat.le_succ_of_le u) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s))
    have b : (x.players.val+1)*m ≤ d*2^s :=
      Nat.mul_le_mul (by omega) (explicit x).2.2.1
    change x.players.val+x.atoms.val+x.states.val+m+x.players.val*m ≤ _
    rw [Nat.add_assoc,Nat.add_comm m,← Nat.succ_mul,Nat.two_mul]
    exact Nat.add_le_add a b
  have h := Nat.le_trans (Full.uniform y.explicit)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 3))
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul' 2 3 s,← Nat.mul_assoc 1232] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 1232*2^3 ≤ 2^14))

private theorem cube (n : Nat) : (n+1)^3 ≤ 2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have h := Nat.pow_le_pow_left (show 4*(n+3+1+1) ≤ 5*(n+3+1) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at h
      rw [show (n+3).succ+3 = (n+3+3)+1 by omega,Nat.pow_succ 2 (n+3+3)]
      omega

theorem frontLinear : front x ≤ 2^(2*budget x+Boundary.implicitSize x+23) := by
  have h := Nat.pow_le_pow_left (cube (budget x)) 2
  rw [← Nat.pow_mul,← Nat.pow_mul] at h
  apply Nat.le_trans (frontFactored x)
  exact Input.widen (Input.product (Nat.le_refl _) (Input.product h (Nat.le_refl _))) (by omega)

theorem durationLinear :
    Full.duration (normalize x).out.explicit ≤
      2^(budget x+3*Boundary.implicitSize x+17) := by
  apply Nat.le_trans (durationFactored x)
  exact Input.widen (Input.product (Nat.le_refl _)
    (Input.product (cube (budget x)) (Nat.le_refl _))) (by omega)

theorem literalLinear :
    front x + Full.duration (normalize x).out.explicit ≤ 2^(4*budget x+24) := by
  have h : Boundary.implicitSize x ≤ budget x := Nat.le_add_left ..
  exact Input.combine (Input.widen (frontLinear x) (by omega))
    (Input.widen (durationLinear x) (by omega))

theorem sharedLinear :
    front x + (normalize x).out.second ≤ 2^(4*budget x+24) := by
  apply Nat.le_trans _ (literalLinear x)
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right ..)

end ATL.Encoding.Guarded.Compression
