import ATL.Encoding.GuardedLinear

/-! REP-005(2,5). For at most K players the normalized table has
polynomial size of degree K in the printed measure. The sum over
locations does not cost another power. Keep the table, the indexed
front end, and the complete physical writer separate. -/
namespace ATL.Encoding.Guarded.Compression
open Listed.Forward Listed.Wire.Pull.Project.Expand

variable {k p q K : Nat}

theorem mention_lt (r : Program k q) (a : Fin k) :
    (mentions r a).length < formulaSize r :=
  Nat.lt_of_le_of_lt (local_le (fun i => (mentions r i).length) a) (mentions_lt r)

private theorem product_power (d : Menus k) (v : Nat) (h : ∀ a, (d a).val ≤ v) :
    entries d ≤ v^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [entries,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (tailMenus d) (fun i => h i.succ)) (h 0)

/-- Each location pays for its own tests. In all but one factor
bound the row size by the sum of all row sizes. -/
private theorem aggregate (m f : Fin q → Nat) (hq : 0 < q) (hk : 0 < k)
    (h : ∀ i, m i ≤ (f i)^k) :
    sum m ≤ (sum f)^k ∧ q + sum m ≤ (q + sum f)^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have w := sum_affine m f ((sum f)^n) 0 (by
    intro i
    rw [Nat.add_zero]
    apply Nat.le_trans (h i)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (local_le f i) _))
  rw [Nat.zero_mul,Nat.add_zero] at w
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_add]
  have z : 0 < q + sum f := by omega
  exact ⟨w,Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos z))
    (Nat.le_trans w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _)))⟩

variable (x : Input)

/-- Any bound on the number of mentions of each player plus one
can serve as the row charge. This also handles renamed actions. -/
theorem tablePower (f : Fin x.states.val → Nat)
    (h : ∀ i a, (mentions (x.rows i).program a).length < f i) :
    let m := (Bare.attach (normalize x).out.explicit).game.transitionCount
    m ≤ (sum f)^x.players.val ∧ x.states.val+m ≤ (x.states.val+sum f)^x.players.val := by
  rw [output,GameBounds.count_eq]
  exact aggregate (fun i => entries (reduced (x.rows i)).menus) f
    x.states.property x.players.property (fun i => product_power _ _
      (fun a => Nat.le_trans (menu_length (x.rows i) a) (h i a)))

theorem tableFixed (hk : x.players.val ≤ K) :
    x.states.val + (Bare.attach (normalize x).out.explicit).game.transitionCount ≤
      (Boundary.implicitSize x)^K := by
  have t := tablePower x (fun i => formulaSize (x.rows i).program)
    (fun i a => mention_lt _ a)
  have q := x.states.property
  exact Nat.le_trans t.2 (Nat.pow_le_pow_right (by omega) hk)

/-- A bound for the states and normalized table entries suffices
to price the original front end, including positional access. -/
theorem frontByTable {B : Nat}
    (h : x.states.val + (Bare.attach (normalize x).out.explicit).game.transitionCount ≤ B) :
    front x ≤ 2^16*((budget x+1)^6*B) := by
  let d := budget x+1
  let y := (normalize x).out
  have ds : y.players.val+y.atoms.val+y.states.val+1 ≤ d := by
    change x.players.val+x.atoms.val+x.states.val+1 ≤ budget x+1
    unfold budget Boundary.implicitSize
    omega
  have c : x.players.val+x.atoms.val+(normalize x).cost ≤ 420*d^4 := normalize_cost x
  have u : y.units+1 ≤ 421*d^4 := by
    have := Nat.le_trans (charges x) c
    have : 0 < d^4 := Nat.pow_pos (Nat.succ_pos _)
    change (normalize x).out.units+1 ≤ _
    omega
  have q := x.states.property
  have m : (Bare.attach y.explicit).game.transitionCount+1 ≤ B := by
    unfold y
    omega
  have w : d*y.write.cost ≤ (128*421)*(d^6*B) := by
    have e := Nat.le_trans y.write_affine
      (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.mul_le_mul ds u)) m)
    apply Nat.le_trans (Nat.mul_le_mul_left d e)
    rw [Nat.pow_succ d 5,Nat.pow_succ d 4]
    exact Nat.le_of_eq (by ac_rfl)
  have f : d^4 ≤ d^6*B :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 4 ≤ 6))
      (Nat.le_mul_of_pos_right _ (by omega))
  change (normalize x).cost+d*y.write.cost ≤ 65536*(d^6*B)
  omega

theorem durationByTable {B : Nat} (hk : x.players.val ≤ K)
    (h : x.states.val + (Bare.attach (normalize x).out.explicit).game.transitionCount ≤ B) :
    Full.duration (normalize x).out.explicit ≤ 1232*(K+x.atoms.val+(K+1)*B)^3 := by
  let g := (normalize x).out.explicit
  let m := (Bare.attach g).game.transitionCount
  have t : x.players.val*m ≤ K*B := Nat.mul_le_mul hk (Nat.le_trans (Nat.le_add_left ..) h)
  apply Nat.le_trans (Full.uniform g)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change x.players.val+x.atoms.val+x.states.val+m+x.players.val*m ≤ _
  change x.states.val+m ≤ B at h
  rw [Nat.succ_mul]
  omega

theorem frontFixed (hk : x.players.val ≤ K) :
    front x ≤ 2^16*((budget x+1)^6*(Boundary.implicitSize x)^K) :=
  frontByTable x (tableFixed x hk)

theorem durationFixed (hk : x.players.val ≤ K) :
    Full.duration (normalize x).out.explicit ≤
      1232*(K+x.atoms.val+(K+1)*(Boundary.implicitSize x)^K)^3 :=
  durationByTable x hk (tableFixed x hk)

theorem literalFixed (hk : x.players.val ≤ K) :
    front x + Full.duration (normalize x).out.explicit ≤
      2^16*((budget x+1)^6*(Boundary.implicitSize x)^K) +
      1232*(K+x.atoms.val+(K+1)*(Boundary.implicitSize x)^K)^3 :=
  Nat.add_le_add (frontFixed x hk) (durationFixed x hk)

end ATL.Encoding.Guarded.Compression
