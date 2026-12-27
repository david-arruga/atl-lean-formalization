import ATL.Complexity.PortPrefix
import ATL.Complexity.ATSFlagFamily
import ATL.Complexity.HardWriter

/-! Any polynomial transducer on an emitted word provides a forward
stack output. The path up to first halt has the original tick count.
The family reversal theorem charges separately for the final pass. -/
namespace ATL.Complexity.StackPort
open Encoding ATSStack ATSRetained.Family
variable {X : Type} {C : Context X} {u : X → Word} {f : Word → Word}

theorem output (g : Emit C u) (h : HardWriter.Timed f) :
    Emit C (fun x => f (u x)) := by
  obtain ⟨_,_,T,d,clock⟩ := h
  have back : Emit C (fun x => (f (u x)).reverse) := by
    apply g.pass (program T) link (.inr (.inr ())) (2^d) d
    intro x l fits
    obtain ⟨t,le,halt,eq⟩ := clock (u x)
    have size : (u x).length ≤ l := fits ()
    have bound : t ≤ 2^d * (l+1)^d := by
      rw [← Nat.mul_pow]
      exact Nat.le_trans le (Nat.pow_le_pow_left (by omega) d)
    obtain ⟨yes,out⟩ := finish T halt
    exact ⟨_,⟨t,bound,rfl⟩,yes,out.trans (congrArg List.reverse eq)⟩
  simpa only [List.reverse_reverse] using ATSRetained.Family.reverse back

end ATL.Complexity.StackPort
