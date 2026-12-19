import ATL.Encoding.ListedRequestBound

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

def base (B : Nat) := 2^(4*B+6) + (7*Directory.bits B+25)*B

def flatUnit (B : Nat) := 2*Directory.bits B+2

theorem concrete (m : Mode) (x : Source) :
    Directory.subtotal (encode x) + (execute m (encode x)).2.charge ≤
      base (encode x).length + (execute m (encode x)).2.external.length *
        flatUnit (encode x).length := by
  rw [encoded]
  exact Directory.with_requests x (requests m (prefixOf x))

theorem flat_bound (m : Mode) (w : Word) :
    Directory.subtotal w + (execute m w).2.charge ≤
      base w.length + (execute m w).2.external.length * flatUnit w.length := by
  cases h : decode w with
  | none =>
    rw [malformed m w h]
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact Directory.global _
  | some x =>
    rw [(decode_iff ..).mp h]
    exact concrete m x

/-- Count a write to the size vector, a visit read, a log read, and
the two radix reads. Buffering adds a write and a log read per player.
The recorded internal requests include the label and all menu reads. -/
def slots (m : Mode) (t : TraceLog) :=
  let n := t.pairs
  match m with
  | .direct => 5*n
  | .buffered => 7*n + t.internal.length

def vectorSlots (m : Mode) (w : Word) := slots m (execute m w).2

theorem pairs_le (m : Mode) (w : Word) : (execute m w).2.pairs ≤ w.length := by
  cases h : decode w with
  | none => rw [malformed m w h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h,encoded]
    exact once_cap x

theorem vector_exact (x : Source) :
    vectorSlots .direct (encode x) = 5*once (prefixOf x) ∧
    vectorSlots .buffered (encode x) = 7*once (prefixOf x) + full (prefixOf x) := by
  simp [vectorSlots,slots,encoded,observed,internal_eq,direct_count]

def total (m : Mode) (w : Word) :=
  Directory.subtotal w + (execute m w).2.charge +
    vectorSlots m w * (Directory.bits w.length+1)

theorem no_requests (m : Mode) (w : Word) (bad : decode w = none) :
    total m w = Directory.subtotal w := by
  cases m <;> simp [total,vectorSlots,slots,malformed _ w bad]

theorem direct_budget (w : Word) :
    total .direct w ≤ base w.length + directCap w.length * flatUnit w.length +
      5*w.length*(Directory.bits w.length+1) := by
  apply Nat.add_le_add
  · exact Nat.le_trans (flat_bound ..)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (external_length .direct w)) _)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (pairs_le .direct w))

theorem buffered_budget (w : Word) :
    total .buffered w ≤ base w.length + w.length * flatUnit w.length +
      (7*w.length+directCap w.length)*(Directory.bits w.length+1) := by
  apply Nat.add_le_add
  · exact Nat.le_trans (flat_bound ..)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (external_length .buffered w)) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.mul_le_mul_left 7 (pairs_le .buffered w)) (local_length w))

theorem charge_saved (x : Source) :
    (execute .buffered (encode x)).2.charge < (execute .direct (encode x)).2.charge := by
  rw [encoded,encoded]
  exact strictly_less _

end ATL.Encoding.Listed.Wire.Pull.Schedule
