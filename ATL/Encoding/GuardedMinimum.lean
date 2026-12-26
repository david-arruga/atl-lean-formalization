import ATL.Encoding.GuardedExtremal

/-! REP-005(2). Minimize the number of transition entries over
all explicit targets of a given guarded game. The target may change
both the carrier and the legal menus. We require coverage of both
carriers. This is a size question, independent of the reading tariff. -/
namespace ATL.Encoding.Guarded.Minimum
open Compression Listed.Forward
variable {k p q : Nat}

def Fits (hk : 0 < k) (M : Model (Fin k) (Fin q) (Fin p)) (m : Nat) :=
  ∃ (t : Nat) (rs : Fin t → GameRow k p t) (R : Fin q → Fin t → Prop),
    M.AlternatingBisimulation (game hk rs).toModel R ∧
    (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ sum (fun s => entries (rs s).menus) ≤ m

def cap (s : Nat) := if s < 4 then 1 else 2^(s-4)+1

theorem mono {hk : 0 < k} {M : Model (Fin k) (Fin q) (Fin p)} {m n : Nat}
    (a : Fits hk M m) (h : m ≤ n) : Fits hk M n := by
  obtain ⟨t,rs,R,b,c,d,e⟩ := a
  exact ⟨t,rs,R,b,c,d,Nat.le_trans e h⟩

theorem lift {hk : 0 < k} {M N : Model (Fin k) (Fin q) (Fin p)} {m : Nat}
    (b : M.AlternatingBisimulation N Eq) (a : Fits hk N m) : Fits hk M m := by
  obtain ⟨t,rs,R,e,c,d,f⟩ := a
  exact ⟨t,rs,R,through_eq b e,c,d,f⟩

private theorem unit (k : Nat) :
    entries (fun _ : Fin k => ⟨1,by decide⟩) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries]
    exact (Nat.mul_one _).trans ih

/-- A one-state game can always use one entry, irrespective of how
many guard tests or legal moves its presentation contains. -/
theorem singleton (hk : 0 < k) (M : Model (Fin k) (Fin q) (Fin p)) (h : q = 1)
    (labels : Fin q → Vector Bool p)
    (e : ∀ s a, M.label s a ↔ (labels s)[a.val] = true) : Fits hk M 1 := by
  subst q
  let rs : Fin 1 → GameRow k p 1 := fun s => ⟨labels s,fun _ => ⟨1,by decide⟩,fun _ => 0⟩
  let N := (game hk rs).toModel
  have b : M.AlternatingBisimulation N Eq := by
    refine matching M N (fun _ _ _ _ => True) e ?_ ?_ ?_
    · exact fun s a _ => ⟨Classical.choice (N.actionNonempty s a),trivial⟩
    · exact fun s a _ => ⟨Classical.choice (M.actionNonempty s a),trivial⟩
    · exact fun _ _ _ _ => Subsingleton.elim _ _
  refine ⟨1,rs,Eq,b,fun s => ⟨s,rfl⟩,fun s => ⟨s,rfl⟩,?_⟩
  change entries (fun _ : Fin k => ⟨1,by decide⟩) + 0 ≤ 1
  rw [unit]; exact Nat.le_refl _

private theorem grow (a n : Nat) : 2^a + n ≤ 2^(a+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [← Nat.add_assoc a n 1,Nat.pow_succ]
    have := Nat.two_pow_pos (a+n)
    omega

theorem minimum (f : Fin q → Nat) (h : ∀ i, 0 < f i) : 2*q ≤ q + sum f := by
  have u := GameBounds.sum_mono (List.finRange q) (fun _ => 1) f h
  simp only [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one] at u
  unfold sum
  omega

theorem compare {s : Nat} (h : 2*q ≤ s) (hq : 2 ≤ q) :
    2^(s-2*q)+q-1 ≤ cap s := by
  rw [cap,if_neg (by omega)]
  have g := Nat.le_trans (grow (s-2*q) (q-2))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show s-2*q+(q-2) ≤ s-4 by omega))
  have := Nat.two_pow_pos (s-2*q)
  have := Nat.two_pow_pos (s-4)
  omega

theorem dense (x : Input) : Fits x.players.property x.model (cap (Boundary.implicitSize x)) := by
  by_cases e : x.states.val = 1
  · exact mono (singleton x.players.property x.model e (fun s => (x.rows s).labels)
      (fun _ _ => Iff.rfl)) (by unfold cap; split; exact Nat.le_refl _; exact Nat.succ_pos _)
  let y := (normalize x).out
  refine ⟨x.states.val,fun s => (y.rows s).expand,Eq,same_states x,
    fun s => ⟨s,rfl⟩,fun s => ⟨s,rfl⟩,?_⟩
  have t := (tableSharp x).1
  rw [GameBounds.count_eq] at t
  have p := x.states.property
  exact Nat.le_trans t (compare (minimum (fun s => formulaSize (x.rows s).program)
    (fun _ => Nat.succ_pos _)) (by omega))

theorem sparse (x : Sparse.Source) :
    Fits x.players.property (Sparse.model x.rows) (cap (Sparse.printed x)) := by
  refine lift (Sparse.bisimulation x) ?_
  let a := (Sparse.number x).out
  by_cases e : x.states.val = 1
  · exact mono (singleton x.players.property a.model e (fun s => (a.rows s).labels)
      (fun _ _ => Iff.rfl)) (by unfold cap; split; exact Nat.le_refl _; exact Nat.succ_pos _)
  let y := (normalize a).out
  refine ⟨x.states.val,fun s => (y.rows s).expand,Eq,same_states a,
    fun s => ⟨s,rfl⟩,fun s => ⟨s,rfl⟩,?_⟩
  have t := (Sparse.tableSharp x).1
  rw [GameBounds.count_eq] at t
  have p := x.states.property
  exact Nat.le_trans t (compare (minimum (fun s => formulaSize (x.rows s).program)
    (fun _ => Nat.succ_pos _)) (by omega))

end ATL.Encoding.Guarded.Minimum
