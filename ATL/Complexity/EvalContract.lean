import ATL.Complexity.CanonicalDecision

/-! The remaining machine obligation can use the validated flat
directory and instruction body directly, without running a second guard. -/
namespace ATL.Complexity.EvalContract
open Encoding CanonicalDecision

def payload (w : Word) := (FlatEval.readFrame w).bind FlatEval.after
def accepts (w : Word) := (payload w).any WordEval.Result.value = true

theorem summary (x : GameInput) : payload (encodeGame x) = some (WordEval.summary x) := by
  have ok : GameCost.answer (GameCost.scan (encodeGame x)) = true :=
    (GameCost.agrees _).trans ((GameScan.valid_iff ..).mpr ⟨x,rfl⟩)
  have e := congrArg Prod.snd (FlatEval.same_measure (encodeGame x))
  rw [WordEval.measured] at e
  simpa [FlatEval.compute,ok,payload] using e

theorem correct (x : GameInput) : accepts (encodeGame x) ↔ target (encodeGame x) := by
  simp [accepts,summary,WordEval.summary,target,modelCheck]

theorem same {n a : Nat} {M : Machine n a} {T : Nat → Nat} :
    OnImage M accepts T ↔ OnImage M target T := by
  simp only [OnImage,correct]

theorem membership_iff :
    InP target ↔ ∃ n a, ∃ M : Machine n a, ∃ c d : Nat,
      OnImage M accepts (fun i => c*(i+2)^d) := by
  simp only [same,CanonicalDecision.membership_iff]

end ATL.Complexity.EvalContract
