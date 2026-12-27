import ATL.Satisfiability.BlockPlans

/-! Local plans have finite menus when the underlying states and
menus are finite. The witness lists may repeat elements. Nothing here
is enumerated by the formula transformer. -/
namespace ATL.Block
variable {A S X Y : Type}

def Listed (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs

theorem pair (h : Listed X) (k : Listed Y) : Listed (X × Y) := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy⟩ := k
  exact ⟨xs.flatMap fun x => ys.map (Prod.mk x),fun p =>
    List.mem_flatMap.mpr ⟨_,hx p.1,List.mem_map.mpr ⟨_,hy p.2,rfl⟩⟩⟩

theorem tables {B : S → Type} (states : Listed S) (menus : ∀ s, Listed (B s))
    (base : ∀ s, B s) : Listed ((s : S) → B s) := by
  classical
  have aux (xs : List S) : ∃ fs : List ((s : S) → B s),
      ∀ f : (s : S) → B s, ∃ g ∈ fs, ∀ s ∈ xs, g s = f s := by
    induction xs with
    | nil => exact ⟨[base],fun _ => ⟨base,by simp,by simp⟩⟩
    | cons x xs ih =>
      obtain ⟨fs,h⟩ := ih
      obtain ⟨ys,m⟩ := menus x
      let put := fun (g : (s : S) → B s) (y : B x) (s : S) =>
        if e : x = s then e ▸ y else g s
      refine ⟨fs.flatMap (fun g => ys.map (put g)),fun f => ?_⟩
      obtain ⟨g,hg,e⟩ := h f
      refine ⟨put g (f x),List.mem_flatMap.mpr ⟨_,hg,List.mem_map.mpr ⟨_,m _,rfl⟩⟩,?_⟩
      intro s hs
      by_cases a : x = s
      · subst s; simp [put]
      · simp [put,a,e s ((List.mem_cons.mp hs).resolve_left (Ne.symm a))]
  obtain ⟨xs,h⟩ := states
  obtain ⟨fs,k⟩ := aux xs
  refine ⟨fs,fun f => ?_⟩
  obtain ⟨g,hg,e⟩ := k f
  exact (funext fun s => e s (h s)) ▸ hg

theorem plans_listed (G : Game A S) (states : Listed S)
    (menus : ∀ s a, Listed (G.Action s a)) (i : Nat) (s : S) (a : A) :
    Listed ((plans G i).Action s a) := by
  induction i generalizing s with
  | zero => change Listed Unit; exact ⟨[()],fun _ => by simp⟩
  | succ i ih =>
    exact pair (menus s a) (tables states ih
      (fun t => Classical.choice ((plans G i).actionNonempty t a)))

theorem finite_plans {k q p : Nat} (M : FiniteCGS k q p) (i : Nat) (s : Fin q) (a : Fin k) :
    Listed ((plans M.toModel.toGame i).Action s a) :=
  plans_listed _ ⟨List.finRange q,List.mem_finRange⟩
    (fun t b => ⟨List.finRange (M.moveCount t b),List.mem_finRange⟩) i s a

end ATL.Block
