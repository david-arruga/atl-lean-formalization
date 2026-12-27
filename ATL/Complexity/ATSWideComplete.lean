import ATL.Complexity.ATSWideTree
import ATL.Complexity.ATSWideHard

/-! A total binary language for the grammar with strategic Release.
Ill-formed words and invalid games are both rejected. -/
namespace ATL.Complexity.ATSWide
open Encoding Listed ATSCell

theorem on_source (s : Source) (ok : s.Valid) :
    Holds (wire s) ↔ meaning (ATSOracle.model s ok) (read s.formula) s.start := by
  constructor
  · rintro ⟨t,d,v,g⟩
    rw [wire,Wire.roundTrip] at d
    cases d
    exact g
  · exact fun g => ⟨s,Wire.roundTrip _,ok,g⟩

theorem packed (s : Source) (ok : s.Valid) (a : Fin s.atoms.val)
    (f : Tree s.players.val s.atoms.val) :
    Holds (wire {s with formula := pack a f}) ↔ meaning (ATSOracle.model s ok) f s.start := by
  rw [on_source {s with formula := pack a f} ok]
  exact iff_of_eq (congrFun (pack_sound (ATSOracle.model s ok) a f) s.start)

theorem correct {w h : Word} (a : rule.Stable w h) :
    bit h (span w-1) = true ↔ Holds w := by
  by_cases t : ATSSNSAT.Input.Legal w
  · obtain ⟨s,d,ok⟩ := t
    have e : w = wire s := (Wire.decode_iff ..).mp d
    subst w
    have u := ATSService.service_exact ATSSAT.solve ATSSAT.solve_iff s ok
    have g := computed a u s.formula [] ⟨[],rfl⟩ s.start
    rw [rule.last a ok,on_source s ok]
    change bit h (addr s (putTree s.formula []) (width s) s.start) = true ↔ _
    rw [g]
    exact iff_of_eq (congrFun (sound s _ ok u _) s.start)
  · exact iff_of_false (rule.rejected a t) (by rintro ⟨s,d,ok,_⟩; exact t ⟨s,d,ok⟩)

theorem sequential : ATSSequential.Verifiable Holds := by
  obtain ⟨V,p,t⟩ := rule.verifier
  exact ⟨V,4,1,p,rule.projection correct t p⟩

theorem complete :
    InDelta2P Holds ∧ ∀ L, InDelta2P L → HardWriter.Reduces L Holds :=
  ⟨sequential.delta,fun _ => hardness⟩

end ATL.Complexity.ATSWide
