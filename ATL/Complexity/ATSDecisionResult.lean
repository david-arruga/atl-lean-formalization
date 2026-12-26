import ATL.Complexity.ATSDecisionReplay
import ATL.Encoding.ListedEndpoint

/-! MC-011. The SAT endpoint distinguishes both kinds of failure
and both truth values, exactly as running the existing compiler
followed by model checking. It never writes the expanded game.
Tagging the result reuses the same two branches and final bit. -/
namespace ATL.Complexity.ATSDecision
open Encoding ATSService

inductive Result where
  | malformed
  | invalid
  | value (b : Bool)
  deriving DecidableEq, Repr

def Result.bit : Result → Option Bool
  | .value b => some b
  | _ => none

def original (w : Word) : Result :=
  match Listed.Wire.run w with
  | .malformed => .malformed
  | .invalidIntersection => .invalid
  | .emitted v => .value (modelCheck v)

theorem original_bit (w : Word) : (original w).bit = Listed.Wire.decideWord w := by
  rw [Listed.Wire.decide_eq,Listed.Wire.check,original]
  cases Listed.Wire.run w <;> rfl

variable (a : Oracle) (w : Word)

def result : Result :=
  match (ATSDecode.parse w).out with
  | none => .malformed
  | some x =>
    if (ATSCheck.validation a x).out then
      .value (ATSOracle.run x (ATSOracle.view x (service a x))).out[x.start.val]
    else .invalid

theorem bit_eq : (result a w).bit.getD false = accept a w := by
  unfold result accept
  cases (ATSDecode.parse w).out with
  | none => rfl
  | some x =>
    dsimp only [ATSCheck.accept]
    split <;> rfl

theorem agrees (h : Accurate a w) : result a w = original w := by
  have t := (local_decision a w h).1
  unfold result original
  cases e : (ATSDecode.parse w).out with
  | none =>
    rw [ATSDecode.parse_out] at e
    rw [(Listed.Wire.malformed_iff w).mpr e]
  | some x =>
    have g : ∀ u ∈ ATSCheck.queries a x, a u = ATSSAT.solve u := by
      intro u m
      have j : u ∈ queries a w := by rw [queries,e]; exact m
      exact Bool.eq_iff_iff.mpr ((h u j).trans (ATSSAT.solve_iff u).symm)
    have v := ATSCheck.same_validation a ATSSAT.solve x g
    have r := (ATSDecode.parse_iff ..).mp e
    by_cases ok : x.Valid
    · have l := (ATSCheck.validation_iff ATSSAT.solve x ATSSAT.solve_iff).mpr ok
      rw [r,Listed.Wire.run_encode,x.compiled ok]
      dsimp only
      rw [v,if_pos l]
      rw [r,(success a x).1] at t
      rw [ATSCheck.accept,v,if_pos l] at t
      have q : Listed.Wire.check (Listed.Wire.encode x) = some true ↔
          ATSOnWords.Holds (Listed.Wire.encode x) := by
        rw [Listed.Wire.check_iff]
        simp only [ATSOnWords.Holds,Listed.Wire.decode_iff]
        constructor
        · rintro ⟨y,d,b,u⟩; exact ⟨y,b,d,u⟩
        · rintro ⟨y,b,d,u⟩; exact ⟨y,d,b,u⟩
      rw [Listed.Wire.check,Listed.Wire.run_encode,x.compiled ok] at q
      simp only [Option.some.injEq] at q
      exact congrArg Result.value (Bool.eq_iff_iff.mpr (t.trans q.symm))
    · have l := mt (ATSCheck.validation_iff ATSSAT.solve x ATSSAT.solve_iff).mp ok
      rw [r,Listed.Wire.run_encode,x.rejected.mpr ok]
      dsimp only
      rw [v,if_neg l]

theorem compatibility (h : Accurate a w) :
    (result a w).bit = Listed.Wire.decideWord w := by
  rw [agrees a w h,original_bit]

end ATL.Complexity.ATSDecision
