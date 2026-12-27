import ATL.Complexity.ATSStackWriter

/-! Initial work tape construction. The input head counts the rewind,
including the extra step from position one to the left endmarker. The
work head clamps at zero, including on an empty input. -/
namespace ATL.Complexity.ATSStack.Writer
variable {n a : Nat} (M : Machine n a) (readout : Symbol a → Option Bool)

def seed (w : List Bool) (i j : Nat) : Symbol a :=
  if j < i then Machine.initialTape w j else .blank

theorem seed_next (w : List Bool) (i : Nat) (hi : i < w.length) :
    (fun j => if j = i then .input w[i] else seed (a := a) w i j) = seed w (i+1) := by
  funext j
  by_cases h : j = i
  · subst j; simp [seed,Machine.initialTape_get _ _ hi]
  · simp only [seed,if_neg h,show j < i+1 ↔ j < i by omega]

theorem seed_full (w : List Bool) :
    seed (a := a) w w.length = fun j : Nat => Machine.initialTape w j := by
  funext j
  rw [seed]
  split
  · rfl
  · exact (Machine.initialTape_blank w _ (Or.inr (by omega))).symm

theorem load (w : List Bool) (i : Nat) (hi : i ≤ w.length) :
    At M readout w (1+i) .load ⟨i+1,by omega⟩ i (seed w i) [] := by
  induction i with
  | zero =>
    have a : At M readout w 0 .load 0 0 (fun _ => .blank) [] :=
      ⟨rfl,rfl,rfl,rfl,rfl⟩
    have e := a.same rfl .load .right .stay (by rw [Transducer.read_left]; rfl)
    rw [show (seed w 0 : Nat → Symbol _) = (fun _ => .blank) by funext j; simp [seed]]
    have pos : Transducer.shift (w := w) 0 .right = ⟨1,by omega⟩ := by
      apply Fin.ext
      simp [Transducer.shift]
    rw [pos] at e
    exact e
  | succ i ih =>
    have b : i < w.length := by omega
    have e := (ih (by omega)).advance rfl .load .right (.input w[i]) .right none
      (by rw [Transducer.read_bit w i b]; rfl)
    have pos : Transducer.shift (w := w) ⟨i+1,by omega⟩ .right = ⟨i+1+1,by omega⟩ := by
      apply Fin.ext
      simp only [Transducer.shift]; omega
    rw [pos,seed_next w i b] at e
    exact e

theorem rewind (w : List Bool) (k : Nat) (hk : k ≤ w.length+1) :
    At M readout w (w.length+2+k) .rewind ⟨w.length+1-k,by omega⟩
      (w.length-k) (fun j : Nat => Machine.initialTape w j) [] := by
  induction k with
  | zero =>
    have a := (load M readout w w.length (Nat.le_refl _)).same rfl .rewind .stay .stay
      (by rw [Transducer.read_right]; rfl)
    rw [seed_full,show 1+w.length+1 = w.length+2 by omega] at a
    exact a
  | succ k ih =>
    have a := ih (by omega)
    have notLeft : Transducer.read w ⟨w.length+1-k,by omega⟩ ≠ .left := by
      rw [Transducer.read,if_neg (show w.length+1-k ≠ 0 from by omega)]
      cases w[w.length+1-k-1]? <;> simp
    have e := a.same rfl .rewind .left .left (by
      simp only [micro])
    have pos : Transducer.shift (w := w) ⟨w.length+1-k,by omega⟩ .left =
        ⟨w.length+1-(k+1),by omega⟩ := by
      apply Fin.ext
      simp only [Transducer.shift]; omega
    rw [pos,Transducer.move,Nat.sub_sub] at e
    exact e

theorem seeded (w : List Bool) :
    At M readout w (2*w.length+4) (.sim M.start) 0 0
      (fun j : Nat => Machine.initialTape w j) [] := by
  have a := rewind M readout w (w.length+1) (Nat.le_refl _)
  have f : (⟨w.length+1-(w.length+1),by omega⟩ : Transducer.Position w) = 0 := by
    apply Fin.ext; simp
  rw [f,Nat.sub_eq_zero_of_le (Nat.le_succ _)] at a
  have e := a.same rfl (.sim M.start) .stay .stay (by rw [Transducer.read_left]; rfl)
  rw [show w.length+2+(w.length+1)+1 = 2*w.length+4 by omega] at e
  exact e

end ATL.Complexity.ATSStack.Writer
