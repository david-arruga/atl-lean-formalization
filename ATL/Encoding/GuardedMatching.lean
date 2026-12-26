import ATL.Encoding.GuardedBatch

/-! Local action matching suffices for identity bisimulation. The
coalition is matched before a response is known. After a response,
choose matching actions only on the complementary coordinates. -/
namespace ATL.Encoding.Guarded.Compression
variable {A S P : Type}

theorem matchAt (G H : Game A S) (s : S)
    (R : ∀ a, G.Action s a → H.Action s a → Prop)
    (forth : ∀ a x, ∃ y, R a x y) (back : ∀ a y, ∃ x, R a x y)
    (step : ∀ i j, (∀ a, R a (i a) (j a)) → G.next s i = H.next s j) :
    G.MatchesMovesAt H Eq s s := by
  classical
  intro C m
  let n : H.CoalitionMove C s := fun a h => Classical.choose (forth a (m a h))
  refine ⟨n,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  let i : ∀ a, G.Action s a :=
    fun a => if h : C a then m a h else Classical.choose (back a (j a))
  have ok : ∀ a, R a (i a) (j a) := by
    intro a
    unfold i
    split
    · rename_i h
      rw [hj a h]
      exact Classical.choose_spec (forth a (m a h))
    · exact Classical.choose_spec (back a (j a))
  exact ⟨_,⟨i,fun a h => dif_pos h,rfl⟩,step i j ok⟩

theorem matching (G H : Model A S P)
    (R : ∀ s a, G.Action s a → H.Action s a → Prop)
    (atoms : ∀ s v, G.label s v ↔ H.label s v)
    (forth : ∀ s a x, ∃ y, R s a x y) (back : ∀ s a y, ∃ x, R s a x y)
    (step : ∀ s i j, (∀ a, R s a (i a) (j a)) → G.next s i = H.next s j) :
    G.AlternatingBisimulation H Eq := by
  constructor
  · intro s t e; subst t; exact atoms s
  · intro s t e; subst t
    exact matchAt G.toGame H.toGame s (R s) (forth s) (back s) (step s)
  · intro s t e; subst t
    have u := matchAt H.toGame G.toGame s (fun a y x => R s a x y)
      (back s) (forth s) (fun i j h => (step s j i h).symm)
    intro C m
    obtain ⟨n,yes⟩ := u C m
    refine ⟨n,fun x h => ?_⟩
    obtain ⟨y,e,b⟩ := yes x h
    exact ⟨y,e,b.symm⟩

end ATL.Encoding.Guarded.Compression
