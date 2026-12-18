import ATL.Complexity.HardAccumulator

/-! Compute twice the clock width from the two preserved registers. -/
namespace ATL.Complexity.HardDouble
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream
variable {c k n a : Nat} {w : Word} {t : Tape}
open HardAccumulator

def span (k m : Nat) := (m+2)^k+m+2
def budget (c m : Nat) := (4+5*(3*c+2))*(m+2).log2

theorem capacity (m k : Nat) :
    2*span k m ≤ ceiling 1 0 (deadline k m) := by
  have := (Circular.bits_spec m ((m+2)^k)).1
  unfold span ceiling deadline Circular.width
  omega

def machine (c k : Nat) :=
  let step := add k (power k)
  let base := add k 0
  ((((ClockPower.machine c k).chain step).chain base).chain step).chain base

theorem load (s : ClockPower.Finished (ClockPower.machine c k) c k w (budget c w.length))
    (fit : 2*span k w.length < 2^widthAt c w) :
    ∃ t, ClockPower.Ready c k w t ∧ Stage (machine c k) c w t (budget c w.length)
      (2*span k w.length) := by
  obtain ⟨b,h,i,p,ready,o,l⟩ := s
  refine ⟨_,ready,?_⟩
  have start : Stage (ClockPower.machine c k) c w ((ClockPower.machine c k).run w b).tape
      (budget c w.length) 0 := by
    obtain ⟨_,_,data,_,_⟩ := ready.registers
    exact ⟨b,h,i,p,o,l,data.add.valid,fun _ _ _ => rfl,
      Multiply.cleared c w,List.length_replicate,data.add.tmp,Transfer.zeros _⟩
  obtain ⟨hp,hb⟩ := positions k
  obtain ⟨px,base,_⟩ := sources ready
  unfold span at fit
  have s₁ := advance start ready hp px (by omega)
  have s₂ := advance s₁ ready hb base (by omega)
  have s₃ := advance s₂ ready hp px (by omega)
  have s₄ := advance s₃ ready hb base (by omega)
  rw [show 2*span k w.length = w.length+2+((w.length+2)^k+
    (w.length+2+((w.length+2)^k+0))) by unfold span; omega]
  exact s₄

end ATL.Complexity.HardDouble
