import ATL.Encoding.ArrivalStackScan

/-! Synchronous simulation of the complete menu control, including
the observation of first completion. -/
namespace ATL.Encoding.Listed.Forward.Stack

theorem simulate (x : MenuControl.State) (m : Config) (h : sim x m) :
    sim (MenuControl.step x) (tick rule m) := by
  cases x with
  | readMenu s c w a n o =>
    change m = _ at h
    subst m
    cases s with
    | nil => exact ⟨n,rfl⟩
    | cons b s => cases b <;> rfl
  | ask j o =>
    change m = _ at h
    subst m
    obtain ⟨s,n,c,w,a,i⟩ := j
    cases n with
    | zero => cases i <;> rfl
    | succ _ => exact ⟨rfl,rfl,rfl,rfl⟩
  | invoke s n x o => exact transfer s o n x m h
  | turn j n r d o =>
    change m = _ at h
    subst m
    cases r <;> rfl
  | hitCount j n d o =>
    change m = _ at h
    subst m
    cases n <;> rfl
  | putTags j d o =>
    change m = _ at h
    subst m
    cases d <;> rfl
  | done c w a o =>
    obtain ⟨n,rfl⟩ := h
    exact ⟨n,rfl⟩

theorem runs (x : MenuControl.State) (m : Config) (h : sim x m) (n : Nat) :
    sim (MenuControl.run n x) (run rule n m) := by
  induction n generalizing x m with
  | zero => exact h
  | succ n ih => exact ih _ _ (simulate x m h)

theorem observation (x : MenuControl.State) (m : Config) (h : sim x m) :
    m.cpu.mode = .done ↔ MenuControl.stopped x = true := by
  cases x with
  | done c w a o => obtain ⟨_,rfl⟩ := h; simp [MenuControl.stopped]
  | invoke s n x o =>
    cases x <;> simp only [sim] at h
    all_goals first
      | obtain ⟨rfl,_⟩ := h; simp [pack,inner,MenuControl.stopped]
      | simp [h,MenuControl.stopped]
  | _ => simp only [sim] at h; subst m; simp [pack,MenuControl.stopped]

end ATL.Encoding.Listed.Forward.Stack
