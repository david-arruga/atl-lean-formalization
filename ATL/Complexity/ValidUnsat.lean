import ATL.Complexity.ValidSyntax

/-! Flip the answer of the elimination stage alone. Malformed words
and zero-player formulas still fail at the builder. -/
namespace ATL.Complexity.ValidUnsat
open Encoding SATFullInput SATFullDecision DecisionLink DecisionSeq ValidSyntax
open SATFullRow (cost)
open TickPath

def decider := SATPairLayout.relabel wire (follow builder solve.flip)

theorem flip {n a t : Nat} {s v : Tape a} {i j : Int} {M : Machine n a} {b : Bool}
    (h : Call M i s t b j v) : Call M.flip i s t (!b) j v := by
  obtain ⟨q,p,e⟩ := h
  have move {x y : Config n a} {d : Nat} (path : Path M x d y) : Path M.flip x d y := by
    induction path with
    | refl => exact .refl _
    | cons live _ ih =>
      refine .cons (by simp [Machine.flip,live]) ?_
      rw [Machine.flip_tick]
      exact ih
  exact ⟨q,move p,by simp [Machine.flip,e]⟩

theorem rejected {w : Word} (e : SATInput.parse w = none) :
    false = true ↔ unsat w := by
  constructor
  · intro h; cases h
  · rintro ⟨x,eq,pos,_⟩
    rw [(SATInput.parse_iff ..).mpr ⟨eq,pos⟩] at e
    cases e

theorem accepted (x : FormulaInput) (pos : 0 < x.players) :
    (!x.sat) = true ↔ unsat (encodeFormula x) := by
  have neg : (!x.sat) = true ↔ ¬ x.sat = true := by cases x.sat <;> decide
  rw [neg,FormulaInput.sat_iff]
  constructor
  · exact fun h => ⟨x,rfl,pos,h⟩
  · rintro ⟨y,eq,_,no⟩
    have same := congrArg decodeFormula eq
    rw [decodeFormula_encode,decodeFormula_encode] at same
    cases Option.some.inj same
    exact no

theorem decision : decider.DecidesWithin unsat (SATPruneMachine.time cost) := by
  intro w
  obtain ⟨t,le,i,v,path,post⟩ := build w
  have finish {k : Nat} {l : Int} {s : Tape SATLayerResult.W} {b : Bool}
      (p : Call (follow builder solve.flip) 0 (start w) k b l s) :
      decider.FirstHalt w k b := by
    have q := SATPairLayout.call wire inverse p
    rw [input] at q
    exact (initial q).1
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    refine ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,finish (fail _ path),?_⟩
    exact rejected e
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,q⟩ := solve_call x pos
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (SATEnumerate.capacity x)
    have cap := Nat.le_trans hu (SATPruneMachine.monotone _ _ _ _ bound)
    refine ⟨_,Nat.add_le_add le cap,_,finish (pass path (flip q)),?_⟩
    exact accepted x pos

theorem exponential : decider.DecidesWithin unsat (fun n => 2^(364*(n+2)^2)) :=
  decision.mono (SATPruneBound.clock cost 32 1 SATFullRow.bound)

end ATL.Complexity.ValidUnsat
