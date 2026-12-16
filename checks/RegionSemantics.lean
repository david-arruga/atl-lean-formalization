import ATL.Complexity.FrozenFinish

/-! Independent type checks of the interfaces in terms of satisfaction.
Local examples start with evaluated child reports. They do not execute
the children or assume a decoder for a pair of aligned operands. -/
open ATL ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink RegionEval RegionPass

example (w : Word) :
    ∃ t ≤ (224*3^6+81+25)*(w.length+2)^6, ∃ b, NextDecision.machine.FirstHalt w t b ∧
      (b = true ↔ ∃ x, w = encodeGame x ∧ NextDecision.fragment x.formula = true ∧
        x.game.toModel.Satisfies x.formula.decode x.start) := by
  obtain ⟨t,l,p⟩ := NextDecision.decides w
  exact ⟨t,Nat.le_trans l (NextDecision.sextic _),p⟩

variable (x : GameInput) (i : Nat) (c : Vector Bool x.players.val)
  (f g : InputFormula x.players.val x.atoms.val) (st : List (Report x.states.val))
  (room : st.length < x.formula.decode.nodeCount)
local notation "N" => List.length (encodeGame x)

include room in
example (h : CounterCriterion.Site x i (.always c)) :
    ∃ t ≤ 100*(N+2)^5, ∃ v,
      Call FrozenFinish.machine i (FrozenTrack.base x (eval x f :: st)) t true i
        (FrozenTrack.base x (v :: st)) ∧
      ∀ s, atS v s = true ↔ x.game.toModel.Satisfies (InputFormula.always c f).decode s := by
  obtain ⟨t,l,p⟩ := FrozenFinish.safetyCall x i (eval x f) st c (.inr (.inl h)) room
  exact ⟨t,Nat.le_trans l (FrozenFinish.quintic _),eval x (.always c f),p,semantic x _⟩

include room in
example (h : CounterCriterion.Site x i (.until c)) :
    ∃ t ≤ 100*(N+2)^5, ∃ v,
      Call FrozenFinish.finish i
        (TrackProduct.tape (FrozenGate.store x st FrozenTrack.empty (eval x f) (eval x g) 0)
          (RegionSweep.layout x (eval x g :: st))) t true i (FrozenTrack.base x (v :: st)) ∧
      ∀ s, atS v s = true ↔ x.game.toModel.Satisfies (InputFormula.until c f g).decode s := by
  obtain ⟨t,l,p⟩ := FrozenFinish.untilCall x i st (eval x f) (eval x g) c (.inr (.inr h)) room
  exact ⟨t,Nat.le_trans l (FrozenFinish.quintic _),eval x (.until c f g),p,semantic x _⟩
