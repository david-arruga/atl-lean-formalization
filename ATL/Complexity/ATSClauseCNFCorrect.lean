import ATL.Complexity.ATSClauseCNFExtend

/-! Equisatisfiability, including the empty CNF and empty clauses.
The stronger projection theorem keeps the original assignment fixed. -/
namespace ATL.Complexity.ATSClauses.CNF
variable {m b : Nat}

theorem fill_rows (v : Fin (Width m b) → Bool) (t : Nat) (f : Form m)
    (bound : t + volume f ≤ b) (h : Holds f (project v)) :
    ∃ w, Agrees v w t ∧ All w (rows b t f) := by
  induction f generalizing v t with
  | nil =>
    exact ⟨v,fun _ _ => rfl,(all_cons ..).mpr ⟨wins_taut v,by simp [All]⟩⟩
  | cons c f ih =>
    rw [volume_cons] at bound
    let u := write v t true
    have old : Agrees v u t := preserved _ (by omega)
    have hit : Hits (project u) c := by
      rw [old.project_eq]
      exact h c (.head _)
    obtain ⟨y,step,good⟩ := fill_chain u t c (by omega) (fun _ => hit)
    have later : Holds f (project y) := by
      rw [step.project_eq,old.project_eq]
      exact fun _ hx => h _ (.tail _ hx)
    obtain ⟨w,back,ok⟩ := ih y (t+c.length+1) (by omega) later
    have same := step.compose (back.weaken (by omega))
    refine ⟨w,old.compose (same.weaken (by omega)),?_⟩
    rw [rows,all_cons,wins_unit,all_append]
    exact ⟨(same.read (by omega) (by omega)).trans (written _),
      keep_chain c (by omega) back good,ok⟩

def seed (b : Nat) (v : Fin m → Bool) (i : Fin (Width m b)) :=
  if h : i.val < m then v ⟨i.val,h⟩ else false

theorem project_seed (b : Nat) (v : Fin m → Bool) : project (seed b v) = v := by
  funext i
  simp [project,seed,input]

theorem projection (f : Form m) (v : Fin m → Bool) :
    Holds f v ↔ ∃ w, project w = v ∧ All w (rows (volume f) 0 f) := by
  constructor
  · intro h
    obtain ⟨w,e,ok⟩ := fill_rows (seed (volume f) v) 0 f (by omega)
      (by rw [project_seed]; exact h)
    exact ⟨w,e.project_eq.trans (project_seed ..),ok⟩
  · rintro ⟨w,rfl,ok⟩
    exact rows_hold w 0 f ok

theorem correct (f : Form m) : Satisfiable (translate f) ↔ Sat f := by
  refine ⟨sound f,?_⟩
  rintro ⟨v,h⟩
  obtain ⟨w,_,ok⟩ := (projection f v).mp h
  exact (translated f).mpr ⟨w,ok⟩

end ATL.Complexity.ATSClauses.CNF
