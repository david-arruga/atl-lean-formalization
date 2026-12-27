import ATL.Complexity.ATSStackWriterSim

/-! Exact output and first halt of the generic adapter. At each send
step the work head advances by one cell and emits exactly one bit.
Reading the first absent bit takes a final silent step. -/
namespace ATL.Complexity.ATSStack.Writer
variable {n a : Nat} {M : Machine n a} {readout : Symbol a → Option Bool}
  {w z : List Bool} {t h : Nat} {s : Nat → Symbol a}

def Stores (readout : Symbol a → Option Bool) (s : Nat → Symbol a)
    (h : Nat) (z : List Bool) := ∀ i ≤ z.length, readout (s (h+i)) = z[i]?

theorem At.sent (start : At M readout w t .send 0 h s [])
    (valid : Stores readout s h z) (i : Nat) (hi : i ≤ z.length) :
    At M readout w (t+i) .send 0 (h+i) s (z.take i) := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    have b : i < z.length := by omega
    have e := valid i (by omega)
    rw [List.getElem?_eq_getElem b] at e
    have k := (ih (by omega)).advance rfl .send .stay (s (h+i)) .right (some z[i])
      (by rw [micro,e])
    have same : (fun j => if j = h+i then s (h+i) else s j) = s := by
      funext j
      split
      · subst j; rfl
      · rfl
    rw [same] at k
    rw [List.take_succ_eq_append_getElem b]
    exact k

theorem At.print (start : At M readout w t .send 0 h s [])
    (valid : Stores readout s h z) :
    (writer M readout).FirstHalt w (t+z.length+1) ∧
    (writer M readout).output w (t+z.length+1) = z := by
  have a := start.sent valid z.length (Nat.le_refl _)
  rw [List.take_length] at a
  have e := valid z.length (Nat.le_refl _)
  rw [List.getElem?_eq_none (Nat.le_refl _)] at e
  have b := a.same rfl .stop .stay .stay (by rw [micro,e])
  refine ⟨⟨b.status.mpr rfl,?_⟩,b.output⟩
  intro i hi early
  have frozen := ((writer M readout).frozen early
    (show i ≤ t+z.length from by omega)).1
  have bad : (writer M readout).Halted w (t+z.length) := by
    rw [Transducer.Halted,frozen]; exact early
  exact Bool.false_ne_true (a.status.mp bad)

def clock (n t m : Nat) := 2*n+4+t+1+m+1

theorem first (M : Machine n a) (readout : Symbol a → Option Bool) {i : Nat} {b : Bool}
    (halt : M.FirstHalt w i b) (safe : ∀ j ≤ i, 0 ≤ (M.run w j).head)
    (out : ∀ j ≤ z.length, readout ((M.run w i).tape ((M.run w i).head+j)) = z[j]?) :
    (writer M readout).FirstHalt w (clock w.length i z.length) ∧
    (writer M readout).output w (clock w.length i z.length) = z := by
  apply (sending M readout halt (fun j hj => safe j (Nat.le_of_lt hj))).print
  intro j hj
  simp only [Int.natCast_add,Int.toNat_of_nonneg (safe i (Nat.le_refl _))]
  exact out j hj

end ATL.Complexity.ATSStack.Writer
