import ATL.Complexity.MarkerFailure

/-! EXPTIME membership with both the player count and the single atom fixed. Extra unused atom positions are rejected. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open DecisionLink DecisionSeq InputCursor

def language (r : Nat) (w : Word) := matchesBoth r w ∧ SATInput.language w

theorem headers (r : Nat) (x : FormulaInput) :
    matchesBoth r (encodeFormula x) ↔ x.players = r ∧ x.atoms = 1 := by
  constructor
  · rintro ⟨v,h⟩
    unfold encodeFormula putFormula at h
    have d := congrArg readHeader h
    rw [readHeader_putHeader,readHeader_putHeader] at d
    have a := congrArg Prod.snd (Option.some.inj d)
    have b := congrArg readHeader a
    dsimp at b
    rw [readHeader_putHeader,readHeader_putHeader] at b
    exact ⟨congrArg Prod.fst (Option.some.inj d),congrArg Prod.fst (Option.some.inj b)⟩
  · rintro ⟨rfl,e⟩
    exact ⟨putTree x.tree [],by unfold encodeFormula putFormula; rw [← e]⟩

theorem spec (r : Nat) (w : Word) : language r w ↔
    ∃ x : FormulaInput, w = encodeFormula x ∧ x.players = r ∧ x.atoms = 1 ∧
      FiniteSatisfiable x.tree.decode := by
  constructor
  · rintro ⟨m,x,rfl,t⟩
    exact ⟨x,rfl,((headers r x).mp m).1,((headers r x).mp m).2,t⟩
  · rintro ⟨x,rfl,a,b,t⟩
    exact ⟨(headers r x).mpr ⟨a,b⟩,x,rfl,t⟩

def machine (r : Nat) := follow (check _ r) SATFullDecision.machine

theorem decision (r : Nat) : (machine r).DecidesWithin (language r) (FixedDecision.cost (r+2)) := by
  intro w
  unfold machine FixedDecision.cost language
  by_cases m : matchesBoth r w
  · obtain ⟨t,lt,b,h,ok⟩ := SATFullDecision.exponential w
    have a : ∀ a, Call (check a r) 0 (Machine.initialTape w) (2*(r+2)+1) true 0
        (Machine.initialTape w) := by
      obtain ⟨rest,rfl⟩ := m
      exact fun a => successBoth r (InputCursor.start a _)
    exact ⟨_,Nat.add_le_add_left lt _,b,(initial (pass (a _) (FixedDecision.call h))).1,
      ok.trans (and_iff_right m).symm⟩
  · obtain ⟨t,le,j,run⟩ := failureBoth r (InputCursor.start _ w) m
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,(initial (fail SATFullDecision.machine run)).1,by simp [m]⟩

theorem membership (r : Nat) : InEXPTIME (language r) :=
  InEXPTIME.of_bound ⟨_,_,machine r,decision r⟩ (2*(r+2)+366) 2 (FixedDecision.clock (r+2))

end Single

end ATL.Complexity.Marker
