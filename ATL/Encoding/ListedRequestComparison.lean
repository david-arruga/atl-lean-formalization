import ATL.Encoding.ListedGrowth
import ATL.Encoding.ListedRequestBudget

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block


def extra (m : Mode) (w : Word) :=
  let t := (execute m w).2
  t.charge + slots m t * (Directory.bits w.length+1)

theorem split_total (m : Mode) (w : Word) :
    total m w = Directory.subtotal w + extra m w := by
  simp only [total,extra,vectorSlots,Nat.add_assoc]

theorem direct_exact (x : Source) :
    let g := prefixOf x
    extra .direct (encode x) =
      full g * unitCost g + 5*once g * (Directory.bits (encode x).length+1) := by
  simp only [extra,encoded,observed,direct_bill,slots]

theorem buffered_exact (x : Source) :
    let g := prefixOf x
    extra .buffered (encode x) =
      once g * unitCost g + (7*once g + full g) * (Directory.bits (encode x).length+1) := by
  simp only [extra,encoded,observed,buffered_bill,slots,internal_eq,direct_count]

theorem buffering_iff (x : Source) :
    let g := prefixOf x
    total .buffered (encode x) < total .direct (encode x) ↔
      (2*once g + full g)*(Directory.bits (encode x).length+1) <
      (x.states.val + profiles g * x.players.val)*unitCost g := by
  have e := saved (prefixOf x)
  rw [direct_count,buffered_count,Nat.add_assoc] at e
  have d : full (prefixOf x) = once (prefixOf x) +
      (x.states.val + profiles (prefixOf x) * x.players.val) := e
  simp only [split_total,buffered_exact,direct_exact,Nat.add_lt_add_iff_left]
  have z := congrArg (fun n => n * unitCost (prefixOf x)) d
  rw [Nat.add_mul] at z
  rw [z]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem family_counts (n : Nat) :
    let w := encode (Growth.source n)
    (execute .direct w).2.external.length = 2*(n+2) + 2^(n+1)*(n+1) ∧
    (execute .buffered w).2.external.length = 2*(n+1) := by
  simp only [encoded,observed,direct_count,buffered_count,full,profiles_eq,Growth.transitions]
  exact ⟨rfl,rfl⟩

theorem family_cost (n : Nat) :
    let w := encode (Growth.source n)
    let L := 2*(n+2) + 2^(n+1)*(n+1)
    let H := 2*(n+1)
    let c := 2*Directory.bits (2*(n+2))+2
    let d := Directory.bits (23*n+24)+1
    extra .direct w = L*c + 5*H*d ∧ extra .buffered w = H*c + (7*H+L)*d := by
  simp only [direct_exact,buffered_exact,full,profiles_eq,Growth.transitions,Growth.source_length]
  exact ⟨rfl,rfl⟩

theorem small_prefers_direct :
    let w := encode (Growth.source 0)
    total .direct w < total .buffered w := by
  simp only [split_total,Nat.add_lt_add_iff_left]
  rw [(family_cost 0).1,(family_cost 0).2]
  decide

theorem large_prefers_buffer :
    let w := encode (Growth.source 10)
    total .buffered w < total .direct w := by
  simp only [split_total,Nat.add_lt_add_iff_left]
  rw [(family_cost 10).1,(family_cost 10).2]
  decide

end ATL.Encoding.Listed.Wire.Pull.Schedule
