import ATL.Complexity.SATPairInput

/-! Conditional supplied-signature SAT decision on the enlarged alphabet.
The outer loop, input and acceptance retain the original clock. -/
namespace ATL.Complexity.SATPairDecision
open Encoding SATLive SATTableCounter SATPairLayout SATPairInput SATPairLoop
open SATChildView DecisionLink DecisionSeq

def accept := TrackProduct.lift view SATPruneMachine.accept

theorem acceptance (x : FormulaInput) (v : Word) (ok : Fits x v) :
    ∃ t ≤ SATPruneMachine.finish (encodeFormula x).length (2^(dim x)),
      Call accept (-3) (ready x v) t (SATIteration.accepts x v) (-3)
        (ready x (SATRootSlot.result x v)) := by
  obtain ⟨t,le,p⟩ := SATPruneMachine.acceptance x v ok
  exact ⟨t,le,TrackProduct.call view empty p⟩

variable {m : Nat} (M : Machine m SATChildView.width)
def solve := follow (SATPairLoop.machine M) accept
def machine := relabel wire (follow builder (solve M))

theorem solve_call (x : FormulaInput) (pos : 0 < x.players) (C : Nat)
    (test : Checks x M C) :
    ∃ t ≤ SATPruneMachine.cost (encodeFormula x).length (2^(dim x)) C,
      Call (solve M) (-3) (ready x (SATTypeLoop.flags x)) t x.sat (-3)
        (ready x (SATRootSlot.result x (SATIteration.final x))) := by
  obtain ⟨_,le,p⟩ := SATPairLoop.call x M C test
  have ok : Fits x (SATIteration.final x) := by
    rw [Fits,SATIteration.final,SATIteration.width,SATTypeRead.length]
  obtain ⟨_,ht,q⟩ := acceptance x _ ok
  rw [SATIteration.decision x pos] at q
  exact ⟨_,Nat.add_le_add le ht,pass p q⟩

def Implements (T : Nat → Nat) := ∀ x : FormulaInput, 0 < x.players →
  Checks x M (T (encodeFormula x).length)

theorem onWord (T : Nat → Nat) (w : Word)
    (test : ∀ x, SATInput.parse w = some x → Checks x M (T w.length)) :
    ∃ k ≤ SATPruneMachine.time T w.length, ∃ b, (machine M).FirstHalt w k b ∧
      (b = true ↔ SATInput.language w) := by
  obtain ⟨t,le,i,v,path,post⟩ := build w
  have finish {k : Nat} {l : Int} {s : Tape SATChildView.width}
      (p : Call (follow builder (solve M)) 0 (start w) k (suppliedSAT w) l s) :
      (machine M).FirstHalt w k (suppliedSAT w) := by
    have q := SATPairLayout.call wire inverse p
    rw [input] at q
    exact (initial q).1
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    have p := fail (solve M) path
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),_,finish (by rw [SATInput.rejected e]; exact p),
      suppliedSAT_iff w⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,q⟩ := solve_call M x pos _ (test x e)
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (SATEnumerate.capacity x)
    have cap := Nat.le_trans hu (SATPruneMachine.monotone _ _ _ _ bound)
    have p := pass path q
    rw [← onFormula_encode FormulaInput.sat x] at p
    exact ⟨_,Nat.add_le_add le cap,_,finish p,suppliedSAT_iff _⟩

theorem compose (T : Nat → Nat) (test : Implements M T) :
    (machine M).DecidesWithin SATInput.language (SATPruneMachine.time T) := by
  intro w
  apply onWord M T w
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  exact test x pos

theorem sufficient (T : Nat → Nat) (test : Implements M T) (c k : Nat)
    (h : ∀ b, T b ≤ 2^(c*(b+2)^k)) : InEXPTIME SATInput.language :=
  InEXPTIME.of_bound ⟨_,_,machine M,compose M T test⟩ _ _ (SATPruneBound.clock T c k h)

end ATL.Complexity.SATPairDecision
