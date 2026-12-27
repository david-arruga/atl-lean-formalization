import ATL.Satisfiability.BlockEquivalence

/-! Distinguishing examples for the temporal guards. With the wrong
until target a goal that never holds can be claimed one tick after
the boundary. With an unguarded G even an invariant atom is lost. -/
namespace ATL.Block.Timing
def C (a : Fin 2) := a = 0

def loop : Model (Fin 2) Unit (Fin 1) where
  Action _ _ := Unit
  actionNonempty _ _ := ⟨()⟩
  next _ _ := ()
  label _ _ := True

def good : One (Fin 2) := .atom 0
def bad : One (Fin 2) := .neg good
def atRoot := ((),zero 1)
def mid : Unit × Phase 1 := ((),⟨1,by decide⟩)
def N := expand loop

theorem interior_not_marked : ¬ N.Satisfies mark mid :=
  fun h => (by decide : 1 ≠ 0) ((marked loop _ _).mp h)

theorem atStart : N.Satisfies (code good) atRoot :=
  ((N.satisfies_conj ..).mp (encode loop good (s:=()) trivial)).2

theorem safety : N.Satisfies (code (.always C good)) atRoot := by
  have win : loop.safe C (loop.Satisfies good) () :=
    loop.safe_of_invariant C _ (fun _ => True) (fun _ _ => ⟨trivial,loop.cpre_true ..⟩) _ trivial
  exact ((N.satisfies_conj ..).mp (encode loop (.always C good) win)).2

theorem unguardedFails : ¬ N.Satisfies (.always C (code good)) atRoot := by
  intro h
  have g : N.safe C (N.Satisfies (code good)) atRoot := h
  obtain ⟨m,e⟩ := (N.safe_postfixed g).2
  obtain ⟨j,hj⟩ := N.exists_completion C atRoot m
  have u : N.Satisfies (code good) mid := (N.safe_postfixed (e j hj)).1
  exact interior_not_marked ((N.satisfies_conj ..).mp u).1

theorem never : ¬ N.Satisfies (code (.until C good bad)) atRoot := by
  intro h
  have a : ∀ i, Agree (embed 1) (fun s => loop.label s i)
      (N.Satisfies (xs empty bit (slot i))) := by
    rintro i s t rfl
    exact (painted loop i s).symm
  have win : loop.reachUntil C (loop.Satisfies good) (loop.Satisfies bad) () :=
    (truth loop N (sampling loop) a (.until C good bad) () atRoot rfl).mpr h
  exact loop.reachUntil_induction C _ _ (fun _ => False)
    (fun s step => step.elim (fun f => f trivial) (fun u => loop.not_cpre_false C s u.2)) win

theorem wrongTarget : N.Satisfies
    (.until C (.imp mark (code good)) (.imp mark (code bad))) atRoot := by
  let P := N.Satisfies (.imp mark (code good))
  let Q := N.Satisfies (.imp mark (code bad))
  have g : P atRoot := (N.satisfies_imp ..).mpr (fun _ => atStart)
  have f : Q mid := (N.satisfies_imp ..).mpr (fun m => (interior_not_marked m).elim)
  apply (N.reachUntil_unfold C P Q atRoot).mpr
  exact .inr ⟨g,fun _ _ => (),fun _ _ => (N.reachUntil_unfold C P Q mid).mpr (.inl f)⟩

end ATL.Block.Timing
