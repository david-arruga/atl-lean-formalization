import ATL.Satisfiability.BlockEquivalence

/-! A proper coalition needs a plan, even when it acts for just two
rounds. Player one chooses a visible bit. Player zero must copy it.
The first choice of player zero is invisible in the successor. -/
namespace ATL.Block.Observation

def G : Game (Fin 2) (Option Bool) where
  Action _ _ := Bool
  actionNonempty _ _ := ⟨false⟩
  next s j :=
    match s with
    | none => some (j 1)
    | some b => some (j 0 == b)

def coalition (a : Fin 2) := a = 0
def win (s : Option Bool) := s = some true

theorem canCopy : (plans G 2).cpre coalition win none := by
  rw [plans_pre]
  refine ⟨fun _ _ => false,fun j _ => ?_⟩
  change G.cpre coalition win (some (j 1))
  refine ⟨fun _ _ => j 1,fun v e => ?_⟩
  have a : v 0 = j 1 := e 0 rfl
  change some (@BEq.beq Bool _ (v 0) (j 1)) = some true
  rw [a]
  exact congrArg some ((show ∀ x : Bool, (x == x) = true by decide) (j 1))

theorem noFixedReply (first second : Bool) :
    ∃ j v : Fin 2 → Bool, j 0 = first ∧ v 0 = second ∧
      ¬ win (G.next (G.next none j) v) := by
  refine ⟨fun i => if i = 0 then first else !second,fun _ => second,rfl,rfl,?_⟩
  change some (second == !second) ≠ some true
  cases second <;> decide

example (a b : Bool) : G.next none (fun i => if i = 0 then a else b) =
    G.next none (fun i => if i = 0 then !a else b) := rfl

example : ¬ (plans G 2).cpre empty win none := by
  rw [plans_pre]
  intro h
  have g : G.cpre empty win (some false) := (G.cpre_empty_iff _ _).mp h (fun _ => false)
  exact Bool.false_ne_true (Option.some.inj ((G.cpre_empty_iff ..).mp g (fun _ => true)))

end ATL.Block.Observation
