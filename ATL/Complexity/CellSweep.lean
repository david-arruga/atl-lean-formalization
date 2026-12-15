import ATL.Complexity.RegionTape

/-! Sweeps on an absolute interval, independent of all exterior cells. -/
namespace ATL.Complexity.CellSweep
open DecisionLink TickPath RegionTape

variable {n : Nat} {M : Machine n 21} {p q : Fin n} {s : Tape 21} {i : Int}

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

theorem changeCell {x y : Cell} {m : Motion} (live : M.answer p = none)
    (h : s i = x) (cmd : M.transition p x = ⟨q,y,m⟩) :
    Path M ⟨p,i,s⟩ 1 ⟨q,i+m.offset,write s i y⟩ := by
  have e : M.tick ⟨p,i,s⟩ = ⟨q,i+m.offset,write s i y⟩ := by
    simp [Machine.tick,live,h,cmd]; rfl
  rw [← e]
  exact TickPath.step live

theorem through (s : Tape 21) (xs : Strip) (i k : Int) (l : i ≤ k) (u : k < i+xs.length) :
    place s i xs k ∈ xs := by
  induction xs generalizing i with
  | nil => simp at u; omega
  | cons x xs ih =>
    rw [List.length_cons] at u
    rw [place,write]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih _ (by omega) (by omega))

theorem dense {q : Nat} (rs : List (Encoding.RegionPass.Report q)) :
    Symbol.blank ∉ cells rs := by
  induction rs with
  | nil => simp [cells]
  | cons r rs ih => simp [cells,TapeView.raw,sep,ih]

theorem occupied {q : Nat} (rs : List (Encoding.RegionPass.Report q)) (s : Tape 21)
    (k : Int) (l : origin (cells rs) ≤ k) (u : k < -3) :
    store s (cells rs) k ≠ .blank := by
  intro e
  apply dense rs
  rw [← e]
  exact through _ _ _ _ l (by unfold origin; omega)

end ATL.Complexity.CellSweep
