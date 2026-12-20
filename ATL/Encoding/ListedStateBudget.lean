import ATL.Encoding.ListedStateMass
import ATL.Encoding.ListedRadixBudget

namespace ATL.Encoding.Listed.Wire.Pull.StateWork
open Schedule Block

def cap (B : Nat) := envelope B (2^(B/2))

def allowance (m : Mode) (w : Word) : Nat :=
  let t := (Schedule.execute m w).1.1.report
  if t.result = .malformed then 0 else
    min (t.previous.inspections * (3*indexWidth w.length)) (cap w.length)

theorem failed (m : Mode) (w : Word) (bad : decode w = none) :
    allowance m w = 0 := by
  simp [allowance,Schedule.result,(malformed_iff w).mpr bad]

theorem encoded_cost (m : Mode) (x : Source) :
    allowance m (encode x) =
      min (x.inspections * (3*indexWidth (encode x).length)) (cap (encode x).length) := by
  have ok : Wire.run (encode x) ≠ .malformed := by
    rw [Ne,malformed_iff,roundTrip]; simp
  simp only [allowance,Schedule.result,if_neg ok,Path.previous,inspection_total]

theorem covers (m : Mode) (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :
    source x tags ≤ allowance m (encode x) := by
  rw [encoded_cost]
  refine Nat.le_min.mpr ⟨?_,all_decoded x tags⟩
  apply Nat.le_trans (source_bound x tags)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,Nat.le_trans (fits x).states
    (indexWidth_fits _)⟩

theorem bound (m : Mode) (w : Word) : allowance m w ≤ cap w.length := by
  cases h : decode w with
  | none => rw [failed _ _ h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h,encoded_cost]
    exact Nat.min_le_right ..

def total (m : Mode) (w : Word) := Radix.total m w + allowance m w

theorem preserved (w : Word) :
    total .buffered w < total .direct w ↔ Radix.total .buffered w < Radix.total .direct w := by
  unfold total
  simp only [allowance,Schedule.result,Path.previous,Nat.add_lt_add_iff_right]

theorem malformed (m : Mode) (w : Word) (bad : decode w = none) :
    total m w = Directory.subtotal w := by
  rw [total,failed m w bad,Radix.failed m w bad,Nat.add_zero]

theorem direct_bound (w : Word) :
    total .direct w ≤ base w.length + directCap w.length * flatUnit w.length +
      3*(w.length*2^(w.length/2)) + 6*w.length + cap w.length :=
  Nat.add_le_add (Radix.direct_bound w) (bound _ _)

theorem buffered_bound (w : Word) :
    total .buffered w ≤ base w.length + w.length * flatUnit w.length +
      (2*w.length+directCap w.length)*(Directory.bits w.length+1) +
      3*(w.length*2^(w.length/2)) + 6*w.length + cap w.length :=
  Nat.add_le_add (Radix.buffered_bound w) (bound _ _)

end ATL.Encoding.Listed.Wire.Pull.StateWork
