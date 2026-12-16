import ATL.Complexity.PrefixBuildTrace

/-! A clocked compiler from an existing preorder instruction stream.
Its external allowance needs only the length and signature. -/
namespace ATL.Complexity.PrefixCompile
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open PrefixBuilder PrefixAppend PrefixBuildTrace WordPath

def reset (b : Image) : Image := {b with size := 0}
def bound (k n : Nat) := (4*k+7)*n+1

def build (b : Image) (os : List (Op k p)) (clock : Nat) : Option Image :=
  match execute (machine k p) clock (.next (reset b) os) with
  | .done z => some z
  | _ => none

theorem upper (os : List (Op k p)) : cost os ≤ bound k os.length := by
  have l : strategic os ≤ os.length := List.length_filterMap_le _ _
  have := Nat.mul_le_mul_left (4*k+2) l
  unfold cost bound
  rw [Nat.add_mul (4*k) 7]
  simp only [Nat.add_mul] at this ⊢
  omega

theorem complete (b : Image) (f : InputFormula k p) :
    let os := Instructions.code f
    let a := machine k p
    let z := State.next (reset b) os
    let y := emit (reset b) os
    Path a (os.length+k+p+5) z (cost os) (.done y) ∧
    MenuClock.First a z (cost os) ∧
    build b os (bound k f.decode.nodeCount) = some y ∧
    Represents y f ∧ Matches y (RegionRoot.code f) ∧
    ∀ j, f.decode.nodeCount ≤ j → Same y b j := by
  let os := Instructions.code f
  have h := path (reset b) os (B := os.length+k+p+5) (by simp [reset]; omega)
    (by omega) (by omega) (by omega)
  have e : Represents (emit (reset b) os) f := by
    refine ⟨by rw [length]; simp [reset,os],?_⟩
    intro j l
    simpa only [reset,Nat.zero_add] using live (reset b) os j l
  refine ⟨h,MenuClock.of_path h rfl,?_,e,matches_code e,?_⟩
  · have t := upper os
    rw [show os.length = f.decode.nodeCount from Instructions.code_length f] at t
    rw [build,stops h rfl t]
  · intro j l
    exact outside (reset b) os j (.inr (by simpa [reset,os,Instructions.code_length] using l))

theorem loaded (f : InputFormula k p) :
    Instructions.load k p (putTree f []) = some (RegionRoot.code f).toList := by
  rw [Instructions.load_tree,PrefixImage.order]

end ATL.Complexity.PrefixCompile
