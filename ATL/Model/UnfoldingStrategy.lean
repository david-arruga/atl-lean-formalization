import ATL.Model.Unfolding
import ATL.Model.Positional

/-! Strategy correspondence at a fixed root of the state-history unfolding. -/
namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom) {C : Agent → Prop}

/-- At a node, its stored history is precisely the information read by F. -/
def unfoldStrategy (r : State) (F : M.Strategy C) : (M.unfolding r).PositionalStrategy C :=
  fun u => F u.pastRev.reverse u.last

/-- Extend choices on rooted legal histories to the total strategy domain of AHK. -/
noncomputable def foldStrategy (r : State) (move : (M.unfolding r).PositionalStrategy C) :
    M.Strategy C := by
  classical
  exact fun xs s => if h : M.RootedHistory r xs.reverse s then move ⟨xs.reverse,s,h⟩
    else fun a _ => Classical.choice (M.actionNonempty s a)

@[simp] theorem unfold_foldStrategy (r : State) (move : (M.unfolding r).PositionalStrategy C) :
    M.unfoldStrategy r (M.foldStrategy r move) = move := by
  funext u
  obtain ⟨xs,s,h⟩ := u
  have same (ys : List State) (eq : ys = xs) (hy : M.RootedHistory r ys s) :
      move ⟨ys,s,hy⟩ = move ⟨xs,s,h⟩ := by subst ys; rfl
  simp [unfoldStrategy, foldStrategy, h]
  exact same _ (List.reverse_reverse _) _

private theorem unfolding_past {r} {v : Nat → M.HistoryNode r}
    (legal : CTL.PathFrom (M.unfolding r).Edge (.root _ r) v) (i : Nat) :
    (v i).pastRev.reverse = Game.past (fun n => (v n).last) i := by
  induction i with
  | zero => rw [legal.1]; rfl
  | succ i ih =>
    obtain ⟨j,hj⟩ := legal.2 i
    have hist : (v (i+1)).pastRev = (v i).last :: (v i).pastRev :=
      (congrArg Game.HistoryNode.pastRev hj).symm
    rw [hist, List.reverse_cons, ih, Game.past]

/-- On each legal tree path from the root, compatibility with the positional
strategy is equivalent to compatibility of its projection with F. -/
theorem unfolding_outcome_iff {r} (F : M.Strategy C) {v : Nat → M.HistoryNode r}
    (legal : CTL.PathFrom (M.unfolding r).Edge (.root _ r) v) :
    (M.unfolding r).Outcome C (.root _ r) (fun _ => M.unfoldStrategy r F) v ↔
      M.Outcome C r F (fun i => (v i).last) := by
  have hist := M.unfolding_past legal
  constructor
  · intro out
    refine ⟨congrArg Game.HistoryNode.last out.1, fun i => ?_⟩
    obtain ⟨j,agree,step⟩ := out.2 i
    refine ⟨j, fun a ha => ?_, congrArg Game.HistoryNode.last step⟩
    rw [← hist i]; exact agree a ha
  · intro out
    refine ⟨legal.1, fun i => ?_⟩
    obtain ⟨j,agree,step⟩ := out.2 i
    obtain ⟨k,hk⟩ := legal.2 i
    refine ⟨j, fun a ha => ?_, ?_⟩
    · change j a = F (v i).pastRev.reverse (v i).last a ha
      rw [hist i]; exact agree a ha
    · apply Game.HistoryNode.ext
      · have hkPast := congrArg Game.HistoryNode.pastRev hk
        exact hkPast
      · exact step

/-- The projections of all compatible tree paths form exactly the original
outcome set, including when several profiles have the same successor. -/
theorem outcome_iff_exists_unfolding {r} (F : M.Strategy C) (path : Nat → State) :
    M.Outcome C r F path ↔ ∃ v, (M.unfolding r).Outcome C (.root _ r)
      (fun _ => M.unfoldStrategy r F) v ∧ (fun i => (v i).last) = path := by
  constructor
  · intro out
    obtain ⟨v,legal,ends,_⟩ := M.unfolding_path_lift (.root _ r) path (M.pathFrom_of_outcome out)
    have eq := funext ends
    exact ⟨v, (M.unfolding_outcome_iff F legal).mpr (eq ▸ out), eq⟩
  · rintro ⟨v,out,rfl⟩
    exact (M.unfolding_outcome_iff F ((M.unfolding r).pathFrom_of_outcome out)).mp out

/-- Arbitrary objectives on original state plays transfer in both directions. -/
theorem enforces_iff_positional_unfolding (C : Agent → Prop) (r : State) (P : (Nat → State) → Prop) :
    M.Enforces C r P ↔ (M.unfolding r).EnforcesPositional C (.root _ r)
      (fun v => P (fun i => (v i).last)) := by
  constructor
  · rintro ⟨F,wins⟩
    exact ⟨M.unfoldStrategy r F, fun v out =>
      wins _ ((M.outcome_iff_exists_unfolding F _).mpr ⟨v,out,rfl⟩)⟩
  · rintro ⟨move,wins⟩
    refine ⟨M.foldStrategy r move, fun path out => ?_⟩
    obtain ⟨v,follows,rfl⟩ := (M.outcome_iff_exists_unfolding _ _).mp out
    exact wins v (by simpa only [M.unfold_foldStrategy] using follows)

end ATL.Model
