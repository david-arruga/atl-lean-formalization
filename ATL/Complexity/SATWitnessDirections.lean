import ATL.Complexity.SATWitnessTrigger

/-! The spare digit may duplicate a direction. Membership, existence
and universal tests are insensitive to this duplication. -/
namespace ATL.Complexity.SATWitnessDirections
open Encoding TypeElimination.Voting SATProfileDirect SATWitnessTrigger SATProfileStrip

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
local notation "m" => List.length (slots x.tree)
local notation "w" => (m+m)
local notation "N" => (w+1)^x.players

def selected := ((List.finRange N).map fun i => code w x.players i.val).filter (hit x e)

theorem member (ds : List Nat) : ds ∈ selected x e ↔
    (∃ d : RootDigits x.tree, SATVoteDigits.values d = ds) ∧ hit x e ds = true := by
  rw [selected,List.mem_filter,List.mem_map]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,(profile w x.players i).symm⟩
  · rintro ⟨d,rfl⟩
    exact ⟨MoveTable.childIndex d,List.mem_finRange _,SATVoteDigits.complete (by omega) d⟩

theorem covers (hm : 0 < m) (v : RootProfile x.tree) :
    v ∈ Eventuality.directions x.tree e ↔
    ∃ d : RootDigits x.tree, SATVoteDigits.values d ∈ selected x e ∧ direct hm d = v := by
  rw [Eventuality.mem_directions]
  constructor
  · intro h
    exact ⟨encode v,(member ..).mpr ⟨⟨_,rfl⟩,by rw [decoded x e hm,onto]; exact h⟩,onto hm v⟩
  · rintro ⟨d,h,rfl⟩
    rw [← decoded x e hm]
    exact ((member ..).mp h).2

theorem empty (z : m = 0) : selected x e = [] ∧ Eventuality.directions x.tree e = [] := by
  constructor
  · simp [selected,missing x e z]
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    rw [Eventuality.mem_directions,Eventuality.triggers] at h
    obtain ⟨i,_,_⟩ := List.any_eq_true.mp h
    have := i.isLt
    omega

theorem exists_iff (P : List Nat → Prop) (Q : RootProfile x.tree → Prop)
    (ok : ∀ (hm : 0 < m) (d : RootDigits x.tree), P (SATVoteDigits.values d) ↔ Q (direct hm d)) :
    (∃ ds ∈ selected x e, P ds) ↔ ∃ v ∈ Eventuality.directions x.tree e, Q v := by
  by_cases hm : 0 < m
  · constructor
    · rintro ⟨ds,h,p⟩
      obtain ⟨d,rfl⟩ := ((member ..).mp h).1
      exact ⟨_,(covers x e hm _).mpr ⟨d,h,rfl⟩,(ok hm d).mp p⟩
    · rintro ⟨v,h,q⟩
      obtain ⟨d,t,rfl⟩ := (covers x e hm v).mp h
      exact ⟨_,t,(ok hm d).mpr q⟩
  · obtain ⟨a,b⟩ := empty x e (by omega)
    simp [a,b]

end ATL.Complexity.SATWitnessDirections
