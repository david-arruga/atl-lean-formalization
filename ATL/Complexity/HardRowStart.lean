import ATL.Complexity.HardSeedPrint

/-! Allocate two more slots after the guard. Clearing the former home
provides the outer index, and the next slot supplies its shifting copy. -/
namespace ATL.Complexity.HardRowStart
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w
open HardLiveAtom
open HardCompose HardTriple HardRules
variable {x y : Nat} {v : Tape}
local notation "B" => offset c 6 w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardRowBank

theorem extendValid {r : Nat} (valid : Valid c r w t) :
    Valid c (r+1) w (RegisterLoop.cleared c r w t) := by
  intro l lt
  by_cases e : l = r
  · subst l
    exact ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _⟩
  obtain ⟨ds,len,stored⟩ := valid l (by omega)
  exact ⟨ds,len,RegisterLoop.cleared_other e len stored⟩

def readyTape (c : Nat) (w : Word) (t : Tape) :=
  RegisterLoop.cleared c 7 w (RegisterLoop.cleared c 6 w t)

theorem ready (s : Bank c k w t 0) :
    RowState c k w (RegisterLoop.cleared c 5 w (readyTape c w t)) 0 0 0 := by
  have v := extendValid (extendValid s.valid)
  have last := RegisterLoop.cleared_valid v (by decide : 5 < 8)
  have bank : Bank c k w (readyTape c w t) 0 := by
    have small : Valid c 6 w (readyTape c w t) := fun r h => v r (by omega)
    obtain ⟨ds,len,stored,val⟩ := s.index
    refine ⟨HardRange.below s.ready small ?_,small,ds,len,
      RegisterLoop.cleared_other (by decide : 4 ≠ 7) len
        (RegisterLoop.cleared_other (by decide : 4 ≠ 6) len stored),val⟩
    intro q h
    exact (BinaryCounter.frame _ _ _ _ (.inl (by unfold offset at *; omega))).trans
      (BinaryCounter.frame _ _ _ _ (.inl (by unfold offset at *; omega)))
  obtain ⟨ds,len,stored⟩ := v 5 (by decide)
  have F : Change c 5 w (readyTape c w t) (RegisterLoop.cleared c 5 w (readyTape c w t)) :=
    write len stored (List.length_replicate.trans len.symm)
  exact ⟨upper bank last (by decide : 4 < 5) F,last,
    ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _,Transfer.zeros _⟩,
    ⟨_,List.length_replicate,RegisterLoop.cleared_other (by decide : 6 ≠ 5) List.length_replicate
      (RegisterLoop.cleared_other (by decide : 6 ≠ 7) List.length_replicate
        (RegisterLoop.cleared_target _ _ _ _)),Transfer.zeros _⟩⟩

def grow {r : Nat} (T : Transducer r 1) :=
  ((T.chain Adjacent.extend).chain Adjacent.extend).chain HardRowLoop.clear.runOn

theorem allocate {r b : Nat} {T : Transducer r 1}
    (h : T.FirstHalt w b) (o : T.output w b = xs) (i : (T.run w b).input = 0)
    (p : (T.run w b).head = A) (s : Bank c k w (T.run w b).tape 0)
    (l : T.space w b ≤ B) :
    let U := grow T
    ∃ d, U.FirstHalt w d ∧ U.output w d = xs ∧
      (U.run w d).input = 0 ∧ (U.run w d).head = G ∧
      RowState c k w (U.run w d).tape 0 0 0 ∧ U.space w d ≤ offset c 8 w := by
  obtain ⟨d,h₁,i₁,p₁,t₁,o₁,l₁⟩ := RootComplete.allocateAt h i p s.valid l
  obtain ⟨e,h₂,i₂,p₂,t₂,o₂,l₂⟩ := RootComplete.allocateAt h₁ i₁ p₁
    (by rw [t₁]; exact extendValid s.valid) l₁
  rw [t₁] at t₂
  have v := extendValid (extendValid s.valid)
  obtain ⟨bs,len,stored⟩ := v 5 (by decide)
  have reset := (ClaimInit.countdown I (by decide : 5 < 7) (by decide) v len stored).execution
  obtain ⟨z,halt,eq,out,peak⟩ := chain_run (quiet reset) h₂ i₂ p₂ t₂
  rw [List.append_nil,o₂,o₁,o] at out
  refine ⟨z,halt,out,?_,?_,?_,Nat.le_trans (Nat.le_of_eq peak) l₂⟩
  all_goals unfold grow HardRowLoop.clear; rw [eq]
  · rfl
  · rfl
  · exact ready s

end ATL.Complexity.HardRowStart
