import ATL.Encoding.ArrivalRows

/-! Correctness of the listed, numbered forward translation. -/
namespace ATL.Encoding.Listed.Forward
variable (x : GameInput)

theorem start (s : State x) : project x (x.game.number (.start s)) = s := by
  rw [project,x.game.lookup_number]
  rfl

theorem step (t : Id x) (j : (row x (project x t)).Profile) :
    project x ((output x).target.game.transition t j) =
      x.game.transition (project x t) (fun a => action x (project x t) a (j a)) := by
  let r := row x (project x t)
  have h := (resolves x (project x t) j (r.target t j)).mp
    ((r.singleton (valid x t) t j _).mpr rfl)
  change project x (r.target t j) = _
  rw [h,project,x.game.lookup_number]
  rfl

def pick (s : State x) (a : Player x) (i : Act x s a) :=
  Fin.cast (arity x s a).symm i

theorem bisim : x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel
    (fun s t => s = project x t) := by
  rw [Source.same_model]
  constructor
  · intro s t e p
    subst s
    rfl
  · intro s t e C m
    subst s
    refine ⟨fun a ha => pick x (project x t) a (m a ha),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨_,⟨fun a => action x (project x t) a (j a),?_,rfl⟩,(step x t j).symm⟩
    intro a ha
    exact congrArg (action x (project x t) a) (hj a ha)
  · intro t s e C m
    subst s
    refine ⟨fun a ha => action x (project x t) a (m a ha),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    let l := fun a => pick x (project x t) a (j a)
    refine ⟨_,⟨l,?_,rfl⟩,(step x t l).symm⟩
    intro a ha
    exact congrArg (pick x (project x t) a) (hj a ha)

theorem cover :
    ∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R x.start (output x).start :=
  ⟨_,bisim x,fun s => ⟨_,(start x s).symm⟩,fun _ => ⟨_,rfl⟩,(start x x.start).symm⟩

theorem truth (f : Formula (Player x) (Fin x.atoms.val)) (t : Id x) :
    x.game.toModel.Satisfies f (project x t) ↔
      ((output x).system (valid x)).toModel.Satisfies f t :=
  (bisim x).satisfies_iff f (s := project x t) (t := t) rfl

theorem round_trip : (output x).target.check = x.check := by
  apply Bool.eq_iff_iff.mpr
  rw [GameInput.check_correct,GameInput.check_correct]
  exact ((bisim x).satisfies_iff x.formula.decode (s := x.start)
    (t := (output x).start) (start x x.start).symm).symm

end ATL.Encoding.Listed.Forward
