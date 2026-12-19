import ATL.Encoding.ListedRadixCharge

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block


def allowance (m : Mode) (w : Word) : Nat :=
  let t := Schedule.execute m w
  let r := t.1.1.report.previous
  if t.1.1.report.result = .malformed then 0 else
    ceiling (r.menuVisits-t.2.pairs) t.2.pairs (r.directories-t.2.pairs)

theorem allowance_source (m : Mode) (x : Source) :
    allowance m (encode x) = ceiling x.menuEntries (once (prefixOf x)) x.states.val := by
  have hd : (Wire.execute (encode x)).2.directories =
      x.states.val*(x.players.val+1) := by rw [process_on]; rfl
  have ok : Wire.run (encode x) ≠ .malformed := by
    rw [Ne,malformed_iff,roundTrip]; simp
  simp only [allowance,Schedule.result,if_neg ok,Path.previous,hd,menu_total,encoded,
    observed,once,prefixOf,Nat.mul_add,Nat.mul_one]
  congr 1 <;> omega

theorem allowance_failure (m : Mode) (w : Word) (bad : decode w = none) :
    allowance m w = 0 := by
  simp [allowance,Schedule.result,(malformed_iff w).mpr bad]

theorem covers (m : Mode) (x : Source) : sourceCharge x ≤ allowance m (encode x) := by
  rw [allowance_source]
  exact source_ceiling x

theorem linear (m : Mode) (w : Word) : allowance m w ≤ 6*w.length := by
  cases h : decode w with
  | none => rw [allowance_failure _ _ h]; exact Nat.zero_le _
  | some x => rw [(decode_iff ..).mp h,allowance_source]; exact ceiling_bits x

def remaining (m : Mode) (w : Word) :=
  let t := (Schedule.execute m w).2
  match m with
  | .direct => 0
  | .buffered => 2*t.pairs + t.internal.length

theorem slots_eq (m : Mode) (w : Word) :
    remaining m w + 5*(Schedule.execute m w).2.pairs = vectorSlots m w := by
  cases m <;> simp only [remaining,vectorSlots,slots] <;> omega

def actionWork (a : Path.Work) := 2*a.nodes + a.projections

def total (m : Mode) (w : Word) :=
  Directory.subtotal w + (Schedule.execute m w).2.charge +
    remaining m w * (Directory.bits w.length+1) +
    actionWork (Path.meter m w) + allowance m w

theorem balance (m : Mode) (w : Word) :
    total m w + 5*(Schedule.execute m w).2.pairs*(Directory.bits w.length+1) +
      2*(Path.meter m w).options = Path.total m w + allowance m w := by
  unfold total Path.total Schedule.total Path.Work.extra actionWork
  rw [← slots_eq,Nat.add_mul]
  omega

theorem preserved (w : Word) :
    total .buffered w < total .direct w ↔
      Path.total .buffered w < Path.total .direct w := by
  have a := balance .buffered w
  have b := balance .direct w
  cases h : decode w with
  | none =>
    simp only [allowance_failure _ _ h,Schedule.malformed _ _ h,Path.meter_bad _ _ h] at a b
    omega
  | some x =>
    rw [(decode_iff ..).mp h] at a b ⊢
    simp only [allowance_source,encoded,observed,Path.meter_source] at a b
    omega

theorem failed (m : Mode) (w : Word) (bad : decode w = none) :
    total m w = Directory.subtotal w := by
  have e := balance m w
  simpa [Schedule.malformed _ _ bad,Path.meter_bad _ _ bad,Path.malformed _ _ bad,
    allowance_failure _ _ bad] using e

theorem action_bound (m : Mode) (w : Word) :
    actionWork (Path.meter m w) ≤ 3*(w.length*2^(w.length/2)) := by
  cases h : decode w with
  | none => rw [Path.meter_bad _ _ h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h,Path.meter_source]
    have := Path.node_bound x _ (profile_cap (roundTrip x))
    have := Path.cursor_bound x _ (profile_cap (roundTrip x))
    simp only [actionWork]; omega

theorem direct_bound (w : Word) :
    total .direct w ≤ base w.length + directCap w.length * flatUnit w.length +
      3*(w.length*2^(w.length/2)) + 6*w.length := by
  unfold total
  simp only [remaining,Nat.zero_mul,Nat.add_zero]
  apply Nat.add_le_add _ (linear ..)
  apply Nat.add_le_add _ (action_bound ..)
  exact Nat.le_trans (flat_bound ..)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (external_length .direct w)) _)

theorem buffered_bound (w : Word) :
    total .buffered w ≤ base w.length + w.length * flatUnit w.length +
      (2*w.length+directCap w.length)*(Directory.bits w.length+1) +
      3*(w.length*2^(w.length/2)) + 6*w.length := by
  apply Nat.add_le_add _ (linear ..)
  apply Nat.add_le_add _ (action_bound ..)
  apply Nat.add_le_add
  · exact Nat.le_trans (flat_bound ..)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (external_length .buffered w)) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.mul_le_mul_left 2 (pairs_le .buffered w)) (local_length w))

end ATL.Encoding.Listed.Wire.Pull.Radix
