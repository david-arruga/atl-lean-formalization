import ATL.Complexity.MenuCarry

/-! Least significant menu first in the left window. Only a sweep
past the left guard can report exhaustion. -/
namespace ATL.Complexity.MenuSweep
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl MenuCarry

abbrev Digits := List (Nat × Nat)

def marks : Digits → Strip
  | [] => []
  | (i,a) :: ds => digit i a ++ marks ds

def reset : Digits → Digits
  | [] => []
  | (i,a) :: ds => (0,i+a) :: reset ds

def inc : Digits → Option Digits
  | [] => none
  | (i,0) :: ds => (inc ds).map ((0,i) :: ·)
  | (i,a+1) :: ds => some ((i+1,a) :: ds)

def result (ds : Digits) := (inc ds).getD (reset ds)

theorem propagate (i : Nat) (ds : Digits) :
    result ((i,0)::ds) = (0,i) :: result ds ∧
    (inc ((i,0)::ds)).isNone = (inc ds).isNone := by
  cases h : inc ds <;> simp [result,inc,h,reset]

theorem size (i a : Nat) : (digit i a).length = i+a+2 := by
  simp [MenuCarry.digit,used,units,raw,plain,Nat.add_assoc]

theorem sweep (ds : Digits) (l r : Strip) :
    ∃ t ≤ 2*(marks ds).length+1,
      Path carry (prev 0 (marks ds ++ guardCell :: l) r) t
        (view (out (inc ds).isNone) (marks (result ds) ++ guardCell :: l) r) := by
  induction ds generalizing r with
  | nil => exact ⟨1,by decide,right _ _ rfl rfl⟩
  | cons d ds ih =>
    obtain ⟨i,_ | a⟩ := d
    · have h := clear i (marks ds ++ guardCell :: l) r (by simp)
      obtain ⟨t,le,p⟩ := ih ((digit 0 i).reverse ++ r)
      have q := cross i (marks (result ds) ++ guardCell :: l) r (inc ds).isNone
      rw [(propagate i ds).1,(propagate i ds).2,marks,marks,List.append_assoc,List.append_assoc]
      exact ⟨i+2+t+(i+2),by rw [List.length_append,size]; omega,join (join h p) q⟩
    · simp only [result,inc,Option.getD_some,Option.isNone_some,marks,List.append_assoc]
      exact ⟨2*i+5,by rw [List.length_append,size]; omega,advance ..⟩

theorem call (ds : Digits) (l r : Strip) :
    ∃ t ≤ 2*(marks ds).length+2,
      Path carry (prev 0 (marks ds ++ guardCell :: l) (stopCell :: r)) t
        (view (if (inc ds).isNone then 6 else 5) (marks (result ds) ++ guardCell :: l)
          (stopCell :: r)) := by
  obtain ⟨t,le,h⟩ := sweep ds l (stopCell :: r)
  refine ⟨t+1,by omega,join h ?_⟩
  cases (inc ds).isNone <;> exact stay _ _ rfl rfl

end ATL.Complexity.MenuSweep
