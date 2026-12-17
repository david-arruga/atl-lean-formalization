import ATL.Complexity.SATFullInput

/-! Deterministic exponential time for supplied-signature ATL
satisfiability, including the rejection of malformed inputs. -/
namespace ATL.Complexity.SATFullDecision
open Encoding SATLive SATTableCounter SATFullLoop SATFullInput
open SATFullRow (cost)
open DecisionLink DecisionSeq

def solve := follow SATFullLoop.machine (SATFullView.lift SATPruneMachine.accept)
def machine := SATPairLayout.relabel wire (follow builder solve)

theorem solve_call (x : FormulaInput) (pos : 0 < x.players) :
    ∃ t ≤ SATPruneMachine.cost (encodeFormula x).length (2^(dim x))
        (cost (encodeFormula x).length),
      Call solve (-3) (ready x (SATTypeLoop.flags x)) t x.sat (-3)
        (ready x (SATRootSlot.result x (SATIteration.final x))) := by
  obtain ⟨_,le,p⟩ := SATFullLoop.call x pos
  have ok : Fits x (SATIteration.final x) := by
    rw [Fits,SATIteration.final,SATIteration.width,SATTypeRead.length]
  obtain ⟨_,ht,q⟩ := SATPruneMachine.acceptance x _ ok
  rw [SATIteration.decision x pos] at q
  exact ⟨_,Nat.add_le_add le ht,pass p (SATFullView.call q)⟩

theorem decision : machine.DecidesWithin SATInput.language (SATPruneMachine.time cost) := by
  intro w
  obtain ⟨t,le,i,v,path,post⟩ := build w
  have finish {k : Nat} {l : Int} {s : Tape SATLayerResult.W}
      (p : Call (follow builder solve) 0 (start w) k (suppliedSAT w) l s) :
      machine.FirstHalt w k (suppliedSAT w) := by
    have q := SATPairLayout.call wire inverse p
    rw [input] at q
    exact (initial q).1
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    have p := fail solve path
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),_,finish (by rw [SATInput.rejected e]; exact p),
      suppliedSAT_iff w⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,q⟩ := solve_call x pos
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (SATEnumerate.capacity x)
    have cap := Nat.le_trans hu (SATPruneMachine.monotone _ _ _ _ bound)
    have p := pass path q
    rw [← onFormula_encode FormulaInput.sat x] at p
    exact ⟨_,Nat.add_le_add le cap,_,finish p,suppliedSAT_iff _⟩

theorem exponential :
    machine.DecidesWithin SATInput.language (fun n => 2^(364*(n+2)^2)) :=
  decision.mono (SATPruneBound.clock cost 32 1 SATFullRow.bound)

theorem membership : InEXPTIME SATInput.language :=
  InEXPTIME.of_bound ⟨_,_,machine,exponential⟩ 364 2 (fun _ => Nat.le_refl _)

end ATL.Complexity.SATFullDecision
