import ATL.Encoding.ListedPickSource
import ATL.Encoding.ListedStateBudget

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Schedule Block

def cap (B : Nat) := 2^(B/2)*(7*(B/2))/2

def allowance (m : Mode) (w : Word) :=
  let t := Path.meter m w
  let n := min t.projections (2^(w.length/2))
  min ((n*(7*(t.options - (Schedule.execute m w).2.pairs)) + 4*t.projections)/2)
    (cap w.length)

theorem failed (m : Mode) (w : Word) (bad : decode w = none) :
    allowance m w = 0 := by
  simp [allowance,Path.meter_bad _ _ bad]

theorem encoded_cost (m : Mode) (x : Source) :
    allowance m (encode x) =
      let a := Path.projections .cursor x
      let n := min a (2^((encode x).length/2))
      min ((n*(7*(x.menuEntries - once (prefixOf x))) + 4*a)/2) (cap (encode x).length) := by
  simp only [allowance,Path.meter_source,encoded,observed]

theorem covers (m : Mode) (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :
    source x tags ≤ allowance m (encode x) := by
  rw [encoded_cost]
  apply Nat.le_min.mpr
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [Nat.mul_comm]
    exact aggregate x tags _ (fun s => Nat.le_min.mpr ⟨projection_limit x s,
      profile_cap (roundTrip x) s⟩)
  · apply Nat.le_trans (envelope x tags _ (profile_cap (roundTrip x)))
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (menus_half x)))

theorem bound (m : Mode) (w : Word) : allowance m w ≤ cap w.length := Nat.min_le_right ..

theorem independent (w : Word) : allowance .direct w = allowance .buffered w := by
  cases h : decode w with
  | none => rw [failed _ _ h,failed _ _ h]
  | some x => rw [(decode_iff ..).mp h,encoded_cost,encoded_cost]

def total (m : Mode) (w : Word) := StateWork.total m w + allowance m w

theorem preserved (w : Word) :
    total .buffered w < total .direct w ↔ StateWork.total .buffered w < StateWork.total .direct w := by
  rw [total,total,independent,Nat.add_lt_add_iff_right]

theorem malformed (m : Mode) (w : Word) (bad : decode w = none) :
    total m w = Directory.subtotal w := by
  rw [total,failed m w bad,StateWork.malformed m w bad,Nat.add_zero]

theorem direct_bound (w : Word) :
    total .direct w ≤ base w.length + directCap w.length * flatUnit w.length +
      3*(w.length*2^(w.length/2)) + 6*w.length + StateWork.cap w.length + cap w.length :=
  Nat.add_le_add (StateWork.direct_bound w) (bound _ _)

theorem buffered_bound (w : Word) :
    total .buffered w ≤ base w.length + w.length * flatUnit w.length +
      (2*w.length+directCap w.length)*(Directory.bits w.length+1) +
      3*(w.length*2^(w.length/2)) + 6*w.length + StateWork.cap w.length + cap w.length :=
  Nat.add_le_add (StateWork.buffered_bound w) (bound _ _)

end ATL.Encoding.Listed.Wire.Pull.Selection
