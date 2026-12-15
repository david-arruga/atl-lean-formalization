import ATL.Complexity.DualIndex

/-! Sweeps on an absolute interval, independent of all exterior cells. -/
namespace ATL.Complexity.RowMotion
open DecisionLink TickPath RegionTape

variable {n : Nat} {M : Machine n 45} {p q : Fin n} {s : Tape 45} {i : Int}

theorem left (j : Int) (len : Nat) (live : M.answer p = none)
    (cmd : ∀ k, j < k → k ≤ j+len → M.transition p (s k) = ⟨p,s k,.left⟩) :
    Path M ⟨p,j+len,s⟩ len ⟨p,j,s⟩ := by
  induction len with
  | zero => simp; exact .refl _
  | succ len ih =>
    have h := InputCursor.unchanged live rfl (cmd (j+((len+1 : Nat) : Int)) (by omega) (by omega))
    rw [show j+((len+1 : Nat) : Int)+Motion.left.offset = j+len by
      simp [Motion.offset]; omega] at h
    simpa only [Nat.add_comm 1 len] using join h (ih (fun k a b => cmd k a (by omega)))

theorem right (j : Int) (len : Nat) (live : M.answer p = none)
    (cmd : ∀ k, j ≤ k → k < j+len → M.transition p (s k) = ⟨p,s k,.right⟩) :
    Path M ⟨p,j,s⟩ len ⟨p,j+len,s⟩ := by
  induction len with
  | zero => simp; exact .refl _
  | succ len ih =>
    have h := InputCursor.unchanged live rfl (cmd (j+len) (by omega) (by omega))
    rw [show j+((len+1 : Nat) : Int) = j+len+Motion.right.offset by
      simp [Motion.offset]; omega]
    exact join (ih (fun k a b => cmd k a (by omega))) h


theorem step (M : Machine n 45) (s : Tape 45) (i : Int) (p q : Fin n) (m : Motion)
    (live : M.answer p = none) (cmd : M.transition p (s i) = ⟨q,s i,m⟩) :
    Path M ⟨p,i,s⟩ 1 ⟨q,i+m.offset,s⟩ :=
  InputCursor.unchanged live rfl cmd

theorem flip {t : Nat} {b : Bool} {j : Int} {v : Tape 45} (h : Call M i s t b j v) :
    Call M.flip i s t (!b) j v := by
  obtain ⟨q,z,e⟩ := h
  have f {x y : Config n 45} {u : Nat} (a : Path M x u y) : Path M.flip x u y := by
    induction a with
    | refl => exact .refl _
    | cons live _ ih =>
      refine .cons (by simp [Machine.flip,live]) ?_
      rw [Machine.flip_tick]; exact ih
  exact ⟨q,f z,by simp [Machine.flip,e]⟩

end ATL.Complexity.RowMotion
