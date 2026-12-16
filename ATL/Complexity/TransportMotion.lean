import ATL.Complexity.QueryTransport

/-! Sweeps on an absolute interval, independent of all exterior cells. -/
namespace ATL.Complexity.TransportMotion
open DecisionLink TickPath

variable {n a : Nat} {M : Machine n a} {p q : Fin n} {s : Tape a} {i : Int}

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


theorem descend (i j : Int) (le : j ≤ i) (live : M.answer p = none)
    (cmd : ∀ k, j < k → k ≤ i → M.transition p (s k) = ⟨p,s k,.left⟩) :
    Path M ⟨p,i,s⟩ (i-j).toNat ⟨p,j,s⟩ := by
  have h := left j (i-j).toNat live (fun k a b => cmd k a (by omega))
  rwa [show j+(↑(i-j).toNat : Int) = i by omega] at h

theorem ascend (i j : Int) (le : i ≤ j) (live : M.answer p = none)
    (cmd : ∀ k, i ≤ k → k < j → M.transition p (s k) = ⟨p,s k,.right⟩) :
    Path M ⟨p,i,s⟩ (j-i).toNat ⟨p,j,s⟩ := by
  have h := right i (j-i).toNat live (fun k a b => cmd k a (by omega))
  rwa [show i+(↑(j-i).toNat : Int) = j by omega] at h

theorem write {v : Tape a} {m : Motion} (live : M.answer p = none)
    (cmd : M.transition p (s i) = ⟨q,v i,m⟩)
    (rest : ∀ j, j ≠ i → v j = s j) :
    Path M ⟨p,i,s⟩ 1 ⟨q,i+m.offset,v⟩ := by
  have e : M.tick ⟨p,i,s⟩ = ⟨q,i+m.offset,v⟩ := by
    simp only [Machine.tick,live,cmd]
    congr 1
    funext j
    split
    · subst j; rfl
    · exact (rest j (by assumption)).symm
  rw [← e]
  exact step live

end ATL.Complexity.TransportMotion
