import ATL.Complexity.ATSCellTree

/-! The full physical upper bound over all binary words. The
class equivalence realizes the sequential schedule by a fixed NP
oracle controller with paid query formation. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSOnWords
variable {V : Language} {w h : Word}

theorem correct (a : Stable w h) :
    bit h (span w-1) = true ↔ Holds w := by
  by_cases t : ATSSNSAT.Input.Legal w
  · obtain ⟨s,d,ok⟩ := t
    have e : w = wire s := (Wire.decode_iff ..).mp d
    subst w
    have u := ATSService.service_exact ATSSAT.solve ATSSAT.solve_iff s ok
    have g := computed a u s.formula [] ⟨[],rfl⟩ s.start
    rw [last a ok]
    change bit h (addr s (putTree s.formula []) (width s) s.start) = true ↔ _
    rw [g]
    exact ATSOracle.run_correct s ok _ u
  · exact iff_of_false (rejected a t) (by rintro ⟨s,d,ok,_⟩; exact t ⟨s,d,ok⟩)

theorem Rule.projection (R : Rule) {L : Language}
    (sound : ∀ {w h}, R.Stable w h → (bit h (span w-1) = true ↔ L w))
    (v : R.Implements V) (p : InP V) (w : Word) :
    L w ↔ ATSSequential.projection V 4 1 w := by
  obtain ⟨O,_,u⟩ := ATSRoundWitness.uniform p 1
  obtain ⟨a,t⟩ := ATSOracleRounds.exists_replies O w (span w)
  have e := ATSOracleRounds.Exact.consistent (s:=4) (k:=1) (V:=V) (u 4) t
  have g : ATSSequential.Consistent V w (base w) a := by
    rw [Nat.pow_one] at e; exact e
  have r := sound (R.stable v g)
  have l : span w - 1 < span w := by have := spare w; omega
  have d : bit (List.ofFn a) (span w - 1) = a ⟨span w-1,l⟩ := by simp [bit,l]
  rw [d] at r
  have pos : 0 < span w := Nat.zero_lt_of_lt (spare w)
  exact r.symm.trans (ATSSequential.final_iff (p:=span w) pos e).symm

theorem projection (v : Implements V) (p : InP V) (w : Word) :
    Holds w ↔ ATSSequential.projection V 4 1 w :=
  Rule.projection standard correct v p w

theorem sequential : ATSSequential.Verifiable Holds := by
  obtain ⟨V,p,t⟩ := verifier
  exact ⟨V,4,1,p,projection t p⟩

theorem membership : InDelta2P Holds := sequential.delta

theorem listedComplete :
    InDelta2P Holds ∧ ∀ L, InDelta2P L → HardWriter.Reduces L Holds :=
  ⟨membership,fun _ => ATSRetained.totalListedHard⟩

end ATL.Complexity.ATSCell
