import ATL.Encoding.GuardedSparseFixed

/-! REP-005(2,5). With q locations the printed measure pays for
q locations and q unconditional fallbacks. Only the remaining
tests can increase the arities. Concentrating all such tests at
one location gives the largest possible sum of profile counts. -/
namespace ATL.Encoding.Guarded.Compression
open Listed.Forward

private theorem join (a b : Nat) : 2^a + 2^b ≤ 2^(a+b)+1 := by
  obtain ⟨i,u⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos a))
  obtain ⟨j,v⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos b))
  rw [Nat.pow_add,u,v,Nat.succ_mul,Nat.mul_succ]
  omega

private theorem tally {q : Nat} (m f : Fin q → Nat)
    (h : ∀ i, 0 < f i ∧ m i ≤ 2^(f i-1)) (l : List (Fin q)) :
    l.length ≤ (l.map f).sum ∧
    (l.map m).sum+1 ≤ 2^((l.map f).sum-l.length)+l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := h i
    obtain ⟨s,t⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have w := join (f i-1) ((l.map f).sum-l.length)
    rw [show f i+(l.map f).sum-(l.length+1) = f i-1+((l.map f).sum-l.length) by omega]
    omega

private theorem twice_le (q : Nat) : 2*q ≤ 2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    cases q with
    | zero => decide
    | succ q =>
      rw [Nat.pow_succ _ (q+1)]
      omega

/-- Each row's charge must exceed its total number of equality
tests. In particular it can count the guard trees before sparse
action numbering. -/
theorem profilesByTests (x : Input) (f : Fin x.states.val → Nat)
    (h : ∀ i, sum (fun a => (mentions (x.rows i).program a).length) < f i) :
    let m := (Bare.attach (normalize x).out.explicit).game.transitionCount
    let s := x.states.val + sum f
    m ≤ 2^(s-2*x.states.val)+x.states.val-1 ∧ x.states.val+m ≤ 2^(s-x.states.val) := by
  let q := x.states.val
  let rows := fun i => entries (reduced (x.rows i)).menus
  have u (i) : 0 < f i ∧ rows i ≤ 2^(f i-1) := by
    have := h i
    refine ⟨by omega,Nat.le_trans (product_bound _ _ (menu_length (x.rows i))) ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    unfold sum at this
    omega
  have v := tally rows f u (List.finRange q)
  rw [List.length_finRange] at v
  change q ≤ sum f ∧ sum rows+1 ≤ 2^(sum f-q)+q at v
  have w := join (sum f-q) q
  rw [Nat.sub_add_cancel v.1] at w
  have t := twice_le q
  rw [output,GameBounds.count_eq]
  change sum rows ≤ 2^(q+sum f-2*q)+q-1 ∧ q+sum rows ≤ 2^(q+sum f-q)
  rw [Nat.add_sub_cancel_left,show q+sum f-2*q = sum f-q by omega]
  omega

theorem tableSharp (x : Input) :
    let m := (Bare.attach (normalize x).out.explicit).game.transitionCount
    let s := Boundary.implicitSize x
    m ≤ 2^(s-2*x.states.val)+x.states.val-1 ∧ x.states.val+m ≤ 2^(s-x.states.val) :=
  profilesByTests x (fun i => formulaSize (x.rows i).program) (fun _ => mentions_lt _)

end ATL.Encoding.Guarded.Compression

namespace ATL.Encoding.Guarded.Sparse
open Compression Listed.Forward Listed.Wire.Pull.Project.Expand
variable (x : Source)

theorem tableSharp :
    let m := (Bare.attach (normalize (number x).out).out.explicit).game.transitionCount
    let s := printed x
    m ≤ 2^(s-2*x.states.val)+x.states.val-1 ∧ x.states.val+m ≤ 2^(s-x.states.val) := by
  have h (i : Fin x.states.val) :
      sum (fun a => (mentions ((number x).out.rows i).program a).length) <
        formulaSize (x.rows i).program := by
    rw [at_state x i]
    exact Nat.lt_of_le_of_lt (GameBounds.sum_mono _ _ _ (numbered_mentions (x.rows i)))
      (mentions_lt _)
  exact profilesByTests (number x).out (fun i => formulaSize (x.rows i).program) h

/-- This bound counts only transitions. In the complete clock
each location is then charged once in addition to its entries. -/
def profileCap := 2^(printed x-2*x.states.val)+x.states.val-1

theorem frontSharp :
    reducedFront x ≤ (18*units x+44)*printed x +
      2^16*((x.players.val+x.atoms.val+2*printed x+1)^7*(x.states.val+profileCap x)) := by
  let b := (number x).out
  let d := x.players.val+x.atoms.val+2*printed x+1
  have j : budget b+1 ≤ d := Nat.succ_le_succ (Nat.add_le_add_left (printed_bound x) _)
  have w := frontByTable b (B := x.states.val+profileCap x)
    (Nat.add_le_add_left (tableSharp x).1 x.states.val)
  have v := Nat.le_trans w (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left j _)))
  apply Nat.add_le_add (number_linear x)
  apply Nat.le_trans (Nat.mul_le_mul j v)
  rw [Nat.pow_succ d 6]
  exact Nat.le_of_eq (by ac_rfl)

theorem durationSharp :
    Full.duration (normalize (number x).out).out.explicit ≤
      1232*(x.players.val+x.atoms.val+x.states.val+(x.players.val+1)*profileCap x)^3 := by
  let g := (normalize (number x).out).out.explicit
  let m := (Bare.attach g).game.transitionCount
  apply Nat.le_trans (Full.uniform g)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change x.players.val+x.atoms.val+x.states.val+m+x.players.val*m ≤ _
  rw [Nat.add_assoc,Nat.add_comm m,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (tableSharp x).1) _

/-- Only the initial charge depends on the lengths of the supplied
lists. The two remaining terms use the original printed measure. -/
theorem literalSharp :
    reducedFront x + Full.duration (normalize (number x).out).out.explicit ≤
      (18*units x+44)*printed x +
      2^16*((x.players.val+x.atoms.val+2*printed x+1)^7*(x.states.val+profileCap x)) +
      1232*(x.players.val+x.atoms.val+x.states.val+(x.players.val+1)*profileCap x)^3 :=
  Nat.add_le_add (frontSharp x) (durationSharp x)

end ATL.Encoding.Guarded.Sparse
