import ATL.Complexity.ATSSNSATInput
import ATL.Complexity.ATSSNSATReduction

/-! MC-011. A reduction defined on every word. An invalid dependency,
bad reference or other decoding failure produces a fixed false *legal*
pointed game. Positive and negative instances share the same interface.
The writer never calls the semantic function assigning earlier answers. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding ATSClauses

def Legal (w : Word) := ∃ x, Listed.Wire.decode w = some x ∧ x.Valid

def fallback := ATSClauses.Emit.write Binary.noCase

theorem rejected : Legal fallback.out ∧ ¬ ATSOnWords.Holds fallback.out := by
  obtain ⟨⟨x,e,h,_⟩,v⟩ := Binary.target Binary.noCase
  exact ⟨⟨x,e,h⟩,fun p => Binary.no_unsat (v.mp p)⟩

def translate (w : Word) : ATSClauses.Emit.Tape :=
  let v := parse w
  ATSClauses.Emit.extra (v.cost+8) (match v.out with
    | none => fallback
    | some d => write d.game d.positive)

theorem translated (d : Data) :
    (translate (encode d)).out = reduction d.game d.positive := by
  simp only [translate,ATSClauses.Emit.extra,round_trip,(compiled ..).1]

theorem total (w : Word) :
    Legal (translate w).out ∧ (ATSOnWords.Holds (translate w).out ↔ Yes w) := by
  rw [yes_iff]
  dsimp only [translate,ATSClauses.Emit.extra]
  cases e : (parse w).out with
  | none => simp only [rejected.1,rejected.2,reduceCtorEq,false_and,exists_false,
      iff_self,true_and]
  | some d =>
    have t := compiled d.game d.positive
    refine ⟨?_,?_⟩
    · rw [t.1]
      exact ⟨_,Listed.Wire.roundTrip _,legal d.game _ _⟩
    · rw [t.2.1]
      refine ⟨fun a => ⟨d,rfl,a⟩,?_⟩
      rintro ⟨d₁,j,o⟩
      cases j
      exact o

def cost (L : Nat) := budget L+8+fallback.cost+bound L L L

theorem bounded (w : Word) : (translate w).cost ≤ cost w.length := by
  have b := parse_cost w
  dsimp only [translate,ATSClauses.Emit.extra,cost]
  cases e : (parse w).out with
  | none => dsimp only; omega
  | some d =>
    obtain ⟨a,c,g⟩ := dimensions e
    have := Nat.le_trans (compiled d.game d.positive).2.2.2 (bound_mono a c g)
    dsimp only; omega

theorem transfer (w : Word) :
    let t := translate w
    Legal t.out ∧ (ATSOnWords.Holds t.out ↔ Yes w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ cost w.length :=
  ⟨(total w).1,(total w).2,(translate w).paid,bounded w⟩

end ATL.Complexity.ATSSNSAT.Input
