import ATL.Complexity.FlatFinite
namespace ATL.Complexity.FlatSAT.Temporal.Tests
open Encoding

def agent : Vector Bool 1 := #v[true]
def a : Wide 1 1 := .atom 0
def stop : Wide 1 1 := .release agent a (.neg a)

example : paper stop := ⟨trivial,trivial⟩
example : ¬ paper (.next agent stop) := id
example : paperLanguage (encodeFormula ⟨1,1,ATSWide.pack 0 stop⟩) ↔ paperTight stop := by
  rw [show paperLanguage = language true from funext fun _ => propext (decoded _).symm]
  rw [canonical,and_iff_right (by exact ⟨trivial,trivial⟩)]
example : ¬ paperLanguage [] := by rintro ⟨x,h,_⟩; contradiction
example : ¬ originalLanguage [] := by rintro ⟨x,h,_⟩; contradiction

example : InSigma3P originalLanguage := originalComplete.1
example : InSigma3P paperLanguage := paperComplete.1
example : watch .release (· = 2) (· ≤ 2) := by
  rw [release_iff]
  intro i h
  exact Nat.le_of_not_gt (fun b => h 2 b rfl)
example : ¬ watch .reach (· < 1) (· = 2) := by
  rintro ⟨_,rfl,u⟩
  exact Nat.lt_irrefl _ (u 1 (by decide))

#guard position (N:=3) (by decide) 4 == 2
#guard ATSWide.marked (.disj (.atom (0 : Fin 1)) (.atom 0) : InputFormula 1 1)
