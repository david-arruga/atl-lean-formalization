import ATL.Encoding.GuardedMinimum

/-! REP-005(2). Exact worst-case transition count as a function
of the printed size alone. An entry is one joint profile and its
unique destination. Neither computation nor key length is counted. -/
namespace ATL.Encoding.Guarded.Minimum
variable {k p q : Nat}

theorem count_states {hk : 0 < k} {M : Model (Fin k) (Fin q) (Fin p)}
    (h : ∀ i j, (∀ a, M.label i a ↔ M.label j a) → i = j)
    {m : Nat} (ok : Fits hk M m) : q ≤ m := by
  obtain ⟨t,rs,R,b,c,_,e⟩ := ok
  let f := fun s => Classical.choose (c s)
  have rel (s) : R s (f s) := Classical.choose_spec (c s)
  have many : q ≤ t := by
    refine Priority.capacity f fun i j eq => h i j fun a => ?_
    have v := rel i
    rw [eq] at v
    exact (b.atoms v a).trans (b.atoms (rel j) a).symm
  have v := minimum (fun s => entries (rs s).menus) (fun _ => entries_pos _)
  omega

private def small (n : Nat) (extra : Bool) : Input :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨n+1,Nat.succ_pos _⟩,0,fun i =>
    ⟨#v[i == 0],fun _ => ⟨1,by decide⟩,⟨if extra then [(.top,i)] else [],i⟩⟩⟩

private theorem small_bound (n : Nat) (e : Bool) (z : n ≤ 1) {m : Nat}
    (h : Fits (small n e).players.property (small n e).model m) : n+1 ≤ m := by
  refine count_states (M:=(small n e).model) ?_ h
  change ∀ i j : Fin (n+1), (∀ a : Fin 1, (small n e).model.label i a ↔
    (small n e).model.label j a) → i = j
  intro i j w
  have a : (i == 0) = true ↔ (j == 0) = true := w 0
  rw [beq_iff_eq,beq_iff_eq] at a
  have c : i.val = 0 ↔ j.val = 0 :=
    ⟨fun l => congrArg Fin.val (a.mp (Fin.ext l)),fun l => congrArg Fin.val (a.mpr (Fin.ext l))⟩
  omega

theorem witness (s : Nat) (h : 2 ≤ s) :
    ∃ x : Input, Boundary.implicitSize x = s ∧ x.atoms.val = 1 ∧
      ∀ m, Fits x.players.property x.model m → cap s ≤ m := by
  by_cases e : 5 ≤ s
  · have hk : 0 < s-4 := by omega
    refine ⟨Veto.source 0 hk,by rw [Veto.size]; omega,rfl,?_⟩
    rintro m ⟨t,rs,R,b,c,_,a⟩
    rw [cap,if_neg (by omega)]
    exact Nat.le_trans (Veto.lower (n:=0) hk rs b (c (0 : Fin 2))).2 a
  · have l : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases l with rfl | rfl | rfl
    · exact ⟨small 0 false,rfl,rfl,fun _ => small_bound _ _ (by decide)⟩
    · exact ⟨small 0 true,rfl,rfl,fun _ => small_bound _ _ (by decide)⟩
    · exact ⟨small 1 false,rfl,rfl,fun _ => small_bound _ _ (by decide)⟩

theorem worst (s m : Nat) (h : 2 ≤ s) :
    (∀ x : Input, Boundary.implicitSize x = s → Fits x.players.property x.model m) ↔
      cap s ≤ m := by
  constructor
  · intro all
    obtain ⟨x,e,_,w⟩ := witness s h
    exact w _ (all x e)
  · intro a x eq
    exact mono (dense x) (eq.symm ▸ a)

end ATL.Encoding.Guarded.Minimum
