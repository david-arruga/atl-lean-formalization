import ATL.Complexity.SATMarks

/-! A single machine validates and indexes arbitrary input. Only positive
canonical instances are passed to the elimination phase. -/
namespace ATL.Complexity.SATPrepare
open Encoding DecisionLink DecisionSeq SATIndex

abbrev machine := follow (AlphabetLift.extend 12 SATValidation.machine) indexer

def budget (b : Nat) := 89*(b+5)^5

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome l v ∧
      ∀ x, SATInput.parse w = some x → l = w.length ∧ v = result x := by
  obtain ⟨t,le,i,v,path,post⟩ := SATValidation.run w
  have first := AlphabetLift.call 12 path
  rw [AlphabetLift.initial] at first
  have bound := Nat.le_trans le (SATValidation.budget_le _)
  unfold budget
  cases h : SATInput.parse w with
  | none =>
    rw [h] at first
    exact ⟨t,by omega,_,_,fail _ first,by simp⟩
  | some x =>
    rw [h] at first post
    obtain ⟨rfl,rfl⟩ := post rfl
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
    obtain ⟨u,hu,tail⟩ := index x pos
    exact ⟨t+u,by omega,_,_,pass first tail,by simp⟩

theorem complete (w : Word) :
    ∃ t ≤ budget w.length, machine.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        (machine.run w t).head = w.length ∧ (machine.run w t).tape = result x := by
  obtain ⟨t,le,l,v,path,post⟩ := run w
  obtain ⟨halt,head,mem⟩ := initial path
  exact ⟨t,le,halt,by rw [head,mem]; exact post⟩

def Solves {n : Nat} (N : Machine n 21) (T : Nat → Nat) : Prop :=
  ∀ x : FormulaInput, 0 < x.players →
    let b := (encodeFormula x).length
    ∃ t ≤ T b, ∃ l v, Call N b (result x) t x.sat l v

theorem compose {n : Nat} {N : Machine n 21} {T : Nat → Nat} (h : Solves N T) :
    (follow machine N).DecidesWithin SATInput.language (fun b => budget b + T b) := by
  intro w
  obtain ⟨t,le,l,v,path,post⟩ := run w
  suffices ∃ d ≤ budget w.length + T w.length,
      (follow machine N).FirstHalt w d (suppliedSAT w) by
    obtain ⟨d,bound,halt⟩ := this
    exact ⟨d,bound,_,halt,suppliedSAT_iff w⟩
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    rw [SATInput.rejected e]
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),(initial (fail N path)).1⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,_,_,tail⟩ := h x pos
    rw [suppliedSAT,onFormula_encode]
    exact ⟨_,Nat.add_le_add le hu,(initial (pass path tail)).1⟩

end ATL.Complexity.SATPrepare
