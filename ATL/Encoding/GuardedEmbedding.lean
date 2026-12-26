import ATL.Encoding.GuardedBoundary

/-! Each independent singleton move is chosen before the other bits of
the word. The target's own labels then recover the entire word from a
single destination of its ordered program. -/
namespace ATL.Encoding.Guarded.Cube

theorem embed {k q t : Nat} (hk : 0 < k) (r : Fin q → GameRow k k q) (s : Fin q)
    (h : ∀ (a : Fin k) (b : Bool),
      (game hk r).toModel.cpre (fun i => i = a) (fun u => (r u).labels[a.val] = b) s)
    (r' : Fin t → Row k k t) (z : Fin t) (R : Fin q → Fin t → Prop)
    (b : (game hk r).toModel.AlternatingBisimulation
      (game hk fun i => (r' i).expand).toModel R) (rel : R s z) :
    ∃ f : Fin k → Bool → Nat, ∀ u v : Fin k → Bool,
      choose (fun i => f i (u i)) (r' z).program.fallback (r' z).program.rules =
      choose (fun i => f i (v i)) (r' z).program.fallback (r' z).program.rules → u = v := by
  let M := (game hk fun i => (r' i).expand).toModel
  have move (a : Fin k) (v : Bool) :
      M.cpre (fun i => i = a) (fun u => (r' u).labels[a.val] = v) z := by
    refine b.forth.cpre (fun i => i = a) ?_ rel (h a v)
    intro x y e bit
    have same : (r x).labels[a.val] = (r' y).labels[a.val] :=
      Bool.eq_iff_iff.mpr (b.atoms e a)
    exact same.symm.trans bit
  let act : (a : Fin k) → Bool → Fin ((r' z).menus a).val :=
    fun a v => Classical.choose (move a v) a rfl
  let profile (u : Fin k → Bool) : Joint (r' z).menus := fun a => act a (u a)
  have read (u : Fin k → Bool) (a : Fin k) :
      (r' ((r' z).program.run (profile u))).labels[a.val] = u a := by
    refine Classical.choose_spec (move a (u a)) (profile u) ?_
    intro i hi
    cases hi
    rfl
  refine ⟨fun a v => (act a v).val,?_⟩
  intro u v e
  change (r' z).program.run (profile u) = (r' z).program.run (profile v) at e
  funext a
  exact (read u a).symm.trans ((congrArg (fun y => (r' y).labels[a.val]) e).trans (read v a))

end ATL.Encoding.Guarded.Cube
