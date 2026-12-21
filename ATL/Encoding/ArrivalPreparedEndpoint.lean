import ATL.Encoding.ArrivalPreparationCost

/-! All-word agreement and combined event bound with charged preparation. -/
namespace ATL.Encoding.Listed.Forward.Generate

def report (w : Word) : ((Option Word × Tags.Work) × Nat × Nat) × Work :=
  match parse w with
  | none => (((none,⟨0,0,0,0⟩),0,0),⟨0,0,0⟩)
  | some y =>
    let t := assemble y
    (((some t.1.1,t.1.2),t.2),work y)

theorem erase (w : Word) : (report w).1 = Tape.report w := by
  rw [report,parse_eq,Tape.report]
  cases Slices.parse w <;> simp only [Option.map_none,Option.map_some,assemble_eq]

theorem bounds (w : Word) :
    let t := (report w).2
    t.layerBits ≤ w.length^3 ∧ t.layerRecords ≤ w.length^2 ∧ t.cutBits ≤ 3*w.length := by
  rw [report,parse_eq,Slices.parse_eq]
  cases h : decodeGame w with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact charges x

/-- The accounting includes the final payload both as a layer and
as a field supplied to tagging. The validation count refers to the
guard of parse. This function specifies a sum, not a second run. -/
def events (w : Word) : Nat :=
  let (r,t) := report w
  let a := r.1.2
  (GameCost.scan w).2 + a.generatedBits + a.inspectedBits + a.tagBits + a.carryVisits +
    r.2.1 + r.2.2 + (r.1.1.getD []).length + t.layerBits + t.layerRecords + t.cutBits

theorem combined (w : Word) : events w ≤ 30*(w.length+1)^3 := by
  have prev := Tape.combined w
  obtain ⟨a,b,c⟩ := bounds w
  have p := Nat.pow_le_pow_left (Nat.le_succ w.length) 3
  have j := Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 1 ≤ 3 by decide)
  rw [Nat.pow_one] at j
  have i := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ w.length) 2)
    (Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 2 ≤ 3 by decide))
  simp only [Nat.succ_eq_add_one] at p i j
  simp only [events,erase]
  dsimp only [Tape.events] at prev
  omega

theorem endpoint (w : Word) :
    (report w).1.1.1 = Shared.write w ∧
    (((report w).1.1.1.bind Shared.decode).map Shared.expand =
      (decodeGame w).map Forward.output) ∧ events w ≤ 30*(w.length+1)^3 := by
  rw [erase]
  exact ⟨(Tape.output w).1,(Tape.output w).2,combined w⟩

end ATL.Encoding.Listed.Forward.Generate
