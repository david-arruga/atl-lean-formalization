import ATL.Encoding.GuardedNecessary

/-! REP-005(2). One single-node guard per player suffices to make
every player essential. Anyone can keep the play at the marked root.
If all players pass, the successor is unmarked. Remaining states form
a descending chain, so a covering bisimulation cannot merge them. -/
namespace ATL.Encoding.Guarded.Veto
variable {k n : Nat}

abbrev State (n : Nat) := Fin (n+2)

def tests (n : Nat) (as : List (Fin k)) : Rules k (n+2) :=
  as.map fun a => (.atom a 0,0)

theorem veto (f : Fin k → Nat) (as : List (Fin k)) (n : Nat) :
    choose f (Fin.last (n+1)) (tests n as) = 0 ↔ ∃ a ∈ as, f a = 0 := by
  induction as with
  | nil =>
    have h : (Fin.last (n+1) : State n) ≠ 0 := fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
    simp only [tests,List.map_nil,choose,h]
    simp
  | cons a as ih =>
    change (if (Guard.atom a 0).eval f then 0 else choose f (Fin.last (n+1)) (tests n as)) = 0 ↔ _
    by_cases h : f a = 0
    · simp [Guard.eval,h]
    · simp [Guard.eval,h,ih]

def row (k : Nat) (s : State n) : Row k 1 (n+2) :=
  if s = 0 then ⟨#v[true],fun _ => ⟨2,by decide⟩,⟨tests n (List.finRange k),Fin.last (n+1)⟩⟩
  else ⟨#v[false],fun _ => ⟨1,by decide⟩,⟨[],Chain.previous s⟩⟩

def source (n : Nat) (hk : 0 < k) : Input :=
  ⟨⟨k,hk⟩,⟨1,by decide⟩,⟨n+2,Nat.succ_pos _⟩,0,row k⟩

def world (n : Nat) (hk : 0 < k) : Model (Fin k) (State n) (Fin 1) := (source n hk).model

theorem size (n : Nat) (hk : 0 < k) :
    Boundary.implicitSize (source n hk) = k+2*(n+2) := by
  have e (i : Fin (n+1)) : Compression.formulaSize (row k i.succ).program = 1 := by
    rw [row,if_neg (Fin.succ_ne_zero _)]
    rfl
  change n+2 + sum (fun s : State n => Compression.formulaSize (row k s).program) = _
  rw [sum,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  have z : Compression.formulaSize (row k (n:=n) 0).program = k+1 := by
    rw [row,if_pos rfl]
    simp [Compression.formulaSize,tests,List.map_map,Function.comp_def,Guard.size,
      List.map_const',List.sum_replicate_nat]
  simp only [Function.comp_def,e,z,List.map_const',List.sum_replicate_nat,List.length_finRange,
    Nat.mul_one]
  omega

theorem chain (n : Nat) (hk : 0 < k) : Chain.Marked (world n hk) := by
  constructor
  · intro s
    change (row k s).labels[0] = true ↔ _
    by_cases e : s = 0
    · subst s; exact iff_of_true rfl rfl
    · rw [row,if_neg e]
      exact iff_of_false Bool.false_ne_true e
  · intro s h
    change ∀ j : Joint (row k s).menus, (row k s).program.run j = _
    rw [row,if_neg h]
    intro
    rfl

theorem unanimous (n : Nat) (hk : 0 < k) :
    (world n hk).next 0 (fun _ => (1 : Fin 2)) = Fin.last (n+1) := by
  have v (xs : List (Fin k)) :
      choose (fun _ => 1) (Fin.last (n+1)) (tests n xs) = Fin.last (n+1) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  exact v (List.finRange k)

theorem covered {T : Type} (hk : 0 < k) {N : Model (Fin k) T (Fin 1)}
    {R : State n → T → Prop} (b : (world n hk).AlternatingBisimulation N R)
    {t : T} (r : R 0 t) : ∀ s, ∃ u, R s u := by
  have step {s : State n} {u : T} (h : R s u) (j : ∀ a, (world n hk).Action s a) :
      ∃ v, R ((world n hk).next s j) v := by
    obtain ⟨m,f⟩ := b.back h (fun _ => False) (fun _ a => a.elim)
    obtain ⟨v,_,p⟩ := f _ ⟨j,fun _ a => a.elim,rfl⟩
    exact ⟨v,p⟩
  have high := step r (fun _ => (1 : Fin 2))
  rw [unanimous] at high
  have all (i : Nat) : ∀ s : State n, n+1 ≤ s.val+i → ∃ u, R s u := by
    induction i with
    | zero =>
      intro s h
      have e : s = Fin.last (n+1) := Fin.ext (by rw [Fin.val_last]; omega)
      exact e.symm ▸ high
    | succ i ih =>
      intro s h
      by_cases last : s.val = n+1
      · exact ih s (by omega)
      let y : State n := ⟨s.val+1,by omega⟩
      obtain ⟨v,p⟩ := ih y (by simp only [y]; omega)
      let j := fun a => Classical.choice ((world n hk).actionNonempty y a)
      have e := step p j
      rw [(chain n hk).step y (fun u => Nat.succ_ne_zero _ (congrArg Fin.val u)) j] at e
      exact e
  exact fun s => all (n+1) s (by omega)

theorem can (n : Nat) (hk : 0 < k) (a : Fin k) :
    (world n hk).cpre (Priority.alone a) (fun s => s = 0) 0 := by
  refine ⟨fun _ _ => (0 : Fin 2),?_⟩
  intro j eq
  exact (veto (fun i => (j i : Fin 2).val) (List.finRange k) n).mpr
    ⟨a,List.mem_finRange _,congrArg Fin.val (eq a rfl)⟩

theorem cannot (n : Nat) (hk : 0 < k) :
    ¬(world n hk).cpre (fun _ => False) (fun s => s = 0) 0 := by
  rintro ⟨m,h⟩
  have e := h (fun _ => (1 : Fin 2)) (fun _ u => u.elim)
  obtain ⟨_,_,u⟩ := (veto (fun _ => 1) (List.finRange k) n).mp e
  exact Nat.one_ne_zero u

theorem necessary (hk : 0 < k) {q : Nat} (rs : Fin q → GameRow k 1 q)
    {R : State n → Fin q → Prop} (b : (world n hk).AlternatingBisimulation (game hk rs).toModel R)
    {t : Fin q} (r : R 0 t) (a : Fin k) : 2 ≤ ((rs t).menus a).val := by
  by_cases h : 2 ≤ ((rs t).menus a).val
  · exact h
  let N := (game hk rs).toModel
  have c : N.cpre (Priority.alone a) (fun y => N.label y 0) t :=
    b.forth.cpre _ (fun x _ g e => (b.atoms g 0).mp ((chain n hk).mark x |>.mpr e)) r (can n hk a)
  obtain ⟨m,v⟩ := c
  have z : N.cpre (fun _ => False) (fun y => N.label y 0) t := by
    refine ⟨fun _ e => e.elim,fun j _ => v j ?_⟩
    intro i hi
    change i = a at hi
    subst i
    change (j a : Fin ((rs t).menus a).val) = (m a rfl : Fin ((rs t).menus a).val)
    have w : (game hk rs).moveCount t a ≤ 1 := Nat.le_of_not_gt h
    exact Fin.ext (by omega)
  exact False.elim (cannot n hk (b.back.cpre _ (fun _ x g e =>
    ((chain n hk).mark x).mp ((b.atoms g 0).mpr e)) r z))

end ATL.Encoding.Guarded.Veto
