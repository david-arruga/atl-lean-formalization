import ATL.Encoding.ListedSetRows

namespace ATL.Encoding.Listed.Sets
variable {A S P : Type}

def Embeds (M N : IndexedATS A S P) :=
  ∀ s a (i : M.Choice s a), ∃ j : N.Choice s a, ∀ t, M.allows s a i t ↔ N.allows s a j t

theorem proposal {M N : IndexedATS A S P} (h : Embeds M N)
    (s : S) (C : A → Prop) (m : M.Proposal C s) :
    ∃ n : N.Proposal C s, ∀ t, M.contains C s m t ↔ N.contains C s n t := by
  refine ⟨fun a ha => Classical.choose (h s a (m a ha)),fun t => ?_⟩
  exact forall_congr' (fun a => forall_congr' (fun ha =>
    Classical.choose_spec (h s a (m a ha)) t))

theorem match_moves {M N : IndexedATS A S P} (f : Embeds M N) (b : Embeds N M)
    (s : S) : M.toModel.MatchesMovesAt N.toModel.toGame Eq s s := by
  intro C m
  obtain ⟨n,hn⟩ := proposal f s C m
  refine ⟨n,fun t ht => ⟨t,?_,rfl⟩⟩
  obtain ⟨a,u,hu⟩ := (N.response_iff C s n t).mpr ht
  obtain ⟨v,hv⟩ := proposal b s (fun a => ¬ C a) u
  exact (M.response_iff C s m t).mp ⟨(hn t).mpr a,v,(hv t).mp hu⟩

theorem bisim (x : Source) (ok : x.Valid) :
    x.target.game.toModel.AlternatingBisimulation (normalize x).target.game.toModel Eq := by
  let M := x.system ok
  let N := (normalize x).system ((validity x).mpr ok)
  have f : Embeds M N := fun s => forward (x.rows s)
  have b : Embeds N M := fun s => backward (x.rows s)
  constructor
  · intro s t e p; cases e; rfl
  · intro s t e; cases e; exact match_moves f b s
  · intro s t e; cases e
    intro C m
    obtain ⟨n,h⟩ := match_moves b f s C m
    refine ⟨n,fun v hv => ?_⟩
    obtain ⟨u,hu,e⟩ := h v hv
    exact ⟨u,hu,e.symm⟩

theorem invariant (x : Source) (ok : x.Valid)
    (f : Formula (Fin x.players.val) (Fin x.atoms.val)) (s : Fin x.states.val) :
    x.target.game.toModel.Satisfies f s ↔
      (normalize x).target.game.toModel.Satisfies f s :=
  (bisim x ok).satisfies_iff f (s := s) rfl

end ATL.Encoding.Listed.Sets
