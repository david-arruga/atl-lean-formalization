import ATL.Encoding.GuardedDemand

/-! REP-005(2). Lower bounds that hold for every alternating-bisimilar
target. The target need only match a single root. The root menu bound
even applies to non-finite targets, stated there as an injection. -/
namespace ATL.Encoding.Guarded.Priority
variable {k d : Nat} {T : Type}

theorem actions (hk : 0 < k) {N : Model (Fin k) T (Fin 1)}
    {R : Location k d → T → Prop} (b : (world d hk).AlternatingBisimulation N R)
    {t : T} (r : R 0 t) (a : Fin k) :
    ∃ f : Fin (d+1) → N.Action t a, ∀ v w, f v = f w → v = w := by
  let P (v : Fin (d+1)) (y : T) := ∃ x, R x y ∧ demand a v x
  have move (v : Fin (d+1)) : N.cpre (alone a) (P v) t :=
    b.forth.cpre _ (fun x _ h u => ⟨x,h,u⟩) r (can hk a v)
  let m := fun v => Classical.choose (move v)
  refine ⟨fun v => m v a rfl,?_⟩
  intro v w e
  have both : N.cpre (alone a) (fun y => P v y ∧ P w y) t := by
    refine ⟨m v,fun j g => ⟨Classical.choose_spec (move v) j g,
      Classical.choose_spec (move w) j ?_⟩⟩
    intro i hi
    change i = a at hi
    subst i
    exact (g a rfl).trans e
  refine incompatible hk a v w (b.back.cpre _ ?_ r both)
  rintro y x h ⟨⟨z,f,u⟩,⟨z',f',u'⟩⟩
  exact ⟨unique N hk b f h ▸ u,unique N hk b f' h ▸ u'⟩

theorem capacity {n : Nat} (f : Fin d → Fin n) (h : ∀ i j, f i = f j → i = j) :
    d ≤ n := by
  have s : ((List.finRange d).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange d).imp fun {i j} e t => e (h i j t))
  have sub : (List.finRange d).map f ⊆ List.finRange n := fun i _ => List.mem_finRange i
  simpa only [List.length_map,List.length_finRange] using s.length_le_of_subset sub

theorem product (m : Menus k) (h : ∀ a, d ≤ (m a).val) : d^k ≤ entries m := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [entries,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (tailMenus m) (fun a => h a.succ)) (h 0)

theorem any_root (hk : 0 < k) {q : Nat} (rows : Fin q → GameRow k 1 q)
    {R : Location k d → Fin q → Prop}
    (b : (world d hk).AlternatingBisimulation (game hk rows).toModel R)
    {t : Fin q} (r : R 0 t) :
    (d+1)^k ≤ entries (rows t).menus := by
  refine product _ fun a => ?_
  obtain ⟨f,h⟩ := actions hk b r a
  exact capacity f h

/-- At fixed positive k the source size is affine in d, while a
single target row requires at least the kth power of d+1. -/
theorem power (d : Nat) (hk : 0 < k) :
    Boundary.implicitSize (source d hk) = 3*(k*d)+2 ∧
    ∀ q (rows : Fin q → GameRow k 1 q) (R : Location k d → Fin q → Prop),
      (world d hk).AlternatingBisimulation (game hk rows).toModel R →
      (∃ t, R 0 t) → (d+1)^k ≤ sum (fun s => entries (rows s).menus) := by
  refine ⟨size d hk,?_⟩
  rintro q rows R b ⟨t,r⟩
  exact Nat.le_trans (any_root hk rows b r) (local_le (fun s => entries (rows s).menus) t)

/-- A request and a pass per player already suffice. The player
count grows, the proposition count stays at one. -/
theorem exponential (hk : 0 < k) :
    Boundary.implicitSize (source 1 hk) = 3*k+2 ∧
    ∀ q (rows : Fin q → GameRow k 1 q) (R : Location k 1 → Fin q → Prop),
      (world 1 hk).AlternatingBisimulation (game hk rows).toModel R →
      (∃ t, R 0 t) → 2^k ≤ sum (fun s => entries (rows s).menus) := by
  exact ⟨by rw [size]; omega,(power 1 hk).2⟩

end ATL.Encoding.Guarded.Priority
