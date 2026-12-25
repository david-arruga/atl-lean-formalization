import ATL.Complexity.SerialGuard
import ATL.Complexity.SerialCompare

/-! Exact recognition for forests of universal trees. An allowed mask
is literally one zero bit in the source language. -/
namespace ATL.Complexity.Serial
open Encoding Instructions SerialMaps
variable {p n d : Nat} {r t : Word}

inductive Forest (p : Nat) : Nat → Word → Prop where
  | nil : Forest p 0 []
  | cons {n : Nat} {t : Word} (f : InputFormula 1 p) (ok : (code f).all allowed = true)
      (tail : Forest p n t) : Forest p (n+1) (putTree f t)

def token (p : Nat) : Word → Option (Nat × Word)
  | false :: false :: false :: r => (readIndex p r).map fun it => (0,it.2)
  | false :: false :: true :: r => some (1,r)
  | false :: true :: false :: r => some (2,r)
  | false :: true :: true :: false :: r | true :: false :: false :: false :: r => some (1,r)
  | _ => none

theorem peel (h : Forest p (n+1) r) :
    ∃ d t, token p r = some (d,t) ∧ Forest p (n+d) t := by
  cases h with
  | cons f ok tail =>
    cases f <;> simp only [code,List.all_cons,List.all_append,allowed,Bool.and_eq_true,
      decide_eq_true_eq,true_and,Bool.false_eq_true,false_and] at ok
    case atom a => exact ⟨0,_,by simp [putTree,token,readIndex_putIndex],tail⟩
    case neg f => exact ⟨1,_,rfl,.cons f ok tail⟩
    case disj f g => exact ⟨2,_,rfl,.cons f ok.1 (.cons g ok.2 tail)⟩
    case next m f =>
      rw [ok.1]
      exact ⟨1,_,rfl,.cons f ok.2 tail⟩
    case always m f =>
      rw [ok.1]
      exact ⟨1,_,rfl,.cons f ok.2 tail⟩

theorem push (h : token p r = some (d,t)) (tail : Forest p (n+d) t) :
    Forest p (n+1) r := by
  unfold token at h
  split at h
  · obtain ⟨⟨a,u⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rw [(readIndex_iff ..).mp e]
    exact .cons (.atom a) rfl tail
  · cases h; cases tail with | cons f ok fs => exact .cons (.neg f) ok fs
  · cases h
    cases tail with | cons f ok fs =>
      cases fs with | cons g og gs =>
        exact .cons (.disj f g) (by simp only [code,List.all_cons,List.all_append,allowed,ok,og];rfl) gs
  · cases h; cases tail with | cons f ok fs =>
      exact .cons (.next #v[false] f) (by simp only [code,List.all_cons,allowed,ok];rfl) fs
  · cases h; cases tail with | cons f ok fs =>
      exact .cons (.always #v[false] f) (by simp only [code,List.all_cons,allowed,ok];rfl) fs
  · contradiction

theorem smaller (h : token p r = some (d,t)) : t.length+3 ≤ r.length ∧ d ≤ 2 := by
  unfold token at h
  split at h
  · obtain ⟨⟨a,u⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rw [(readIndex_iff ..).mp e]
    simp [putIndex_length]
  all_goals cases h <;> simp <;> omega

theorem forest_iff (h : token p r = some (d,t)) :
    Forest p (n+1) r ↔ Forest p (n+d) t := by
  constructor
  · intro f
    obtain ⟨_,_,a,b⟩ := peel f
    rw [h] at a
    cases a
    exact b
  · exact push h

theorem tree_iff : Forest p 1 r ↔
    ∃ f : InputFormula 1 p, (code f).all allowed = true ∧ r = putTree f [] := by
  constructor
  · intro h
    cases h with | cons f ok fs => cases fs; exact ⟨f,ok,rfl⟩
  · rintro ⟨f,ok,rfl⟩
    exact .cons f ok .nil

end ATL.Complexity.Serial
