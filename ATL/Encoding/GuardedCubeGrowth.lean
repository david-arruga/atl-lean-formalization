import ATL.Encoding.GuardedSparseSeparation

/-! REP-005(1). With unit prices for states and complete profiles,
one related sparse row can require order m log m guard occurrences.
Extra actions at one absorbing leaf fill every gap in the sequence
of cube masses without affecting what each singleton can force. -/
namespace ATL.Encoding.Guarded.Cube
open Compression
variable {k q t : Nat}

/-- Work with the target's legal names directly. The unconditional
guard contributes one additional node beyond the edge charges. -/
theorem sparse_required (hk : 0 < k) (r : Fin q → GameRow k k q) (s : Fin q)
    (h : ∀ (a : Fin k) (v : Bool),
      (game hk r).toModel.cpre (fun i => i = a) (fun u => (r u).labels[a.val] = v) s)
    (rs : Fin t → Sparse.Named k k t) (z : Fin t) (R : Fin q → Fin t → Prop)
    (b : (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R) (rel : R s z) :
    k * 2^k + 2 ≤ 2 * formulaSize (rs z).program := by
  let M := Sparse.model rs
  have move (a : Fin k) (v : Bool) :
      M.cpre (fun i => i = a) (fun u => (rs u).labels[a.val] = v) z := by
    refine b.forth.cpre (fun i => i = a) ?_ rel (h a v)
    intro x y e bit
    have same : (r x).labels[a.val] = (rs y).labels[a.val] :=
      Bool.eq_iff_iff.mpr (b.atoms e a)
    exact same.symm.trans bit
  let act (a : Fin k) (v : Bool) : ((rs z).moves a).Action :=
    Classical.choose (move a v) a rfl
  let profile (u : Fin k → Bool) := fun a => act a (u a)
  have read (u : Fin k → Bool) (a : Fin k) :
      (rs (M.next z (profile u))).labels[a.val] = u a := by
    refine Classical.choose_spec (move a (u a)) (profile u) ?_
    intro i hi
    cases hi
    rfl
  let f := fun a v => (act a v).val
  unfold formulaSize
  rw [Nat.mul_add,Nat.mul_one]
  refine Nat.add_le_add_right (required _ f ?_) 2
  intro u v e
  change M.next z (profile u) = M.next z (profile v) at e
  funext a
  exact (read u a).symm.trans ((congrArg (fun y => (rs y).labels[a.val]) e).trans (read v a))

private theorem scale {F : Nat} (hk : 0 < k) (h : k * 2^k + 2 ≤ 2 * F) :
    2^k * (k+3) ≤ 4 * F := by
  by_cases a : k = 1
  · subst k; omega
  by_cases c : k = 2
  · subst k; omega
  have w := Nat.mul_le_mul_right (2^k) (show k+3 ≤ 2*k by omega)
  rw [Nat.mul_assoc,Nat.mul_comm (k+3)] at w
  omega

/-- The unmodified cube of mass m = 3·2^k + 1. -/
theorem sparse_log (hk : 0 < k) (rs : Fin t → Sparse.Named k k t) (z : Fin t)
    (R : Fin (2^k+1) → Fin t → Prop)
    (b : (game hk (rows k)).toModel.AlternatingBisimulation (Sparse.model rs) R) (rel : R 0 z) :
    let m := 2^k+1 + sum (fun i => entries ((rows k i).menus))
    m * (m.log2+1) ≤ 12 * formulaSize (rs z).program := by
  have v := scale hk (sparse_required hk (rows k) 0 (forces k hk) rs z R b rel)
  have w := Nat.lt_two_pow_self (n := k)
  have a : (3*2^k+1).log2 < k+2 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add]
    omega
  dsimp only
  rw [mass]
  apply Nat.le_trans (Nat.mul_le_mul_left (3*2^k+1) (Nat.succ_le_of_lt a))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add (2^k)]
  rw [Nat.mul_add (2^k)] at v
  omega

private def widen (k e : Nat) : Menus k := fun a =>
  if a.val = 0 then ⟨e+1,Nat.succ_pos _⟩ else ⟨1,by decide⟩

private theorem widen_entries (hk : 0 < k) (e : Nat) :
    entries (widen k e) = e+1 := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [entries]
    change entries (k:=k) (fun _ => (⟨1,by decide⟩ : Block.Positive)) * (e+1) = _
    rw [repeated,Nat.one_pow,Nat.one_mul]

/-- Add e redundant moves for player zero at just the first leaf.
All leaves are still absorbing and keep their original labels. -/
def padded (k e : Nat) : Fin (2^k+1) → GameRow k k (2^k+1) :=
  Fin.cases (root k) fun i =>
    ⟨(leaf i).labels,widen k (if i.val = 0 then e else 0),fun _ => i.succ⟩

private theorem extra (d e : Nat) (hd : 0 < d) :
    sum (fun i : Fin d => (if i.val = 0 then e else 0)+1) = d+e := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [sum,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    simp [Function.comp_def,Fin.succ_ne_zero,List.map_const',List.sum_replicate_nat]
    omega

theorem padded_mass (hk : 0 < k) (e : Nat) :
    2^k+1 + sum (fun i => entries ((padded k e i).menus)) = 3*2^k+1+e := by
  have x : entries ((padded k e 0).menus) = 2^k := repeated k ⟨2,by decide⟩
  have y (i : Fin (2^k)) :
      entries ((padded k e i.succ).menus) = (if i.val = 0 then e else 0)+1 := by
    rw [padded,Fin.cases_succ]
    exact widen_entries hk _
  rw [sum,List.finRange_succ,List.map_cons,List.sum_cons,x,List.map_map]
  simp only [Function.comp_def,y]
  have h := extra _ e (Nat.two_pow_pos k)
  unfold sum at h
  omega

theorem padded_forces (hk : 0 < k) (e : Nat) (a : Fin k) (v : Bool) :
    (game hk (padded k e)).toModel.cpre
      (fun i => i = a) (fun u => (padded k e u).labels[a.val] = v) 0 := by
  have same (u : Fin (2^k+1)) : (padded k e u).labels = (rows k u).labels := by
    cases u using Fin.cases with
    | zero => rfl
    | succ i => simp [padded,rows]
  simp only [same]
  exact forces k hk a v

private theorem window (m : Nat) (hm : 7 ≤ m) :
    ∃ k : Nat, 0 < k ∧ 3*2^k+1 ≤ m ∧ m ≤ 6*2^k := by
  let d := (m-1)/3
  have g : 2 ≤ d := by unfold d; omega
  have p : d ≠ 0 := by omega
  have h : 1 ≤ d.log2 := (Nat.le_log2 p).mpr g
  refine ⟨d.log2,h,?_⟩
  have a := Nat.log2_self_le p
  have b := Nat.lt_log2_self (n:=d)
  rw [Nat.pow_succ] at b
  unfold d at *
  omega

/-- At every mass m ≥ 7 there is a game requiring at least
m·(⌊log₂ m⌋+1)/24 nodes on one related sparse target row. The
signature varies with m and both the state count and each complete
joint profile cost one unit. No coverage beyond the root is needed. -/
theorem sparse_exact (m : Nat) (hm : 7 ≤ m) :
    ∃ (k : Nat) (hk : 0 < k) (q : Nat) (r : Fin q → GameRow k k q) (s : Fin q),
      q + sum (fun i => entries (r i).menus) = m ∧
      ∀ (t : Nat) (rs : Fin t → Sparse.Named k k t) (z : Fin t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R →
        R s z → m * (m.log2+1) ≤ 24 * formulaSize (rs z).program := by
  obtain ⟨k,hk,lo,hi⟩ := window m hm
  let e := m-(3*2^k+1)
  refine ⟨k,hk,2^k+1,padded k e,0,?_,?_⟩
  · rw [padded_mass hk]
    unfold e
    omega
  intro t rs z R b rel
  have v := scale hk (sparse_required hk (padded k e) 0 (padded_forces hk e) rs z R b rel)
  have a : m.log2 < k+3 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add]
    omega
  apply Nat.le_trans (Nat.mul_le_mul hi (Nat.succ_le_of_lt a))
  rw [Nat.mul_assoc]
  omega


/-- All feasible masses, including the initial interval 2…6 where
the single fallback guard already meets the numerical lower bound. -/
theorem sparse_all (m : Nat) (hm : 2 ≤ m) :
    ∃ (k : Nat) (hk : 0 < k) (q : Nat) (r : Fin q → GameRow k k q) (s : Fin q),
      q + sum (fun i => entries (r i).menus) = m ∧
      ∀ (t : Nat) (rs : Fin t → Sparse.Named k k t) (z : Fin t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R →
        R s z → m * (m.log2+1) ≤ 24 * formulaSize (rs z).program := by
  by_cases h : 7 ≤ m
  · exact sparse_exact m h
  let r : Fin 1 → GameRow 1 1 1 := fun _ =>
    ⟨#v[false],fun _ => ⟨m-1,by omega⟩,fun _ => 0⟩
  refine ⟨1,by decide,1,r,0,?_,?_⟩
  · change 1 + (1 * (m-1) + 0) = m
    omega
  intro t rs z R _ _
  have g : m.log2 < 3 := (Nat.log2_lt (by omega)).mpr (by omega)
  have l : m.log2+1 ≤ 3 := g
  have := Nat.mul_le_mul (show m ≤ 6 by omega) l
  unfold formulaSize
  omega

end ATL.Encoding.Guarded.Cube
