import ATL.Complexity.TreeBuilder

namespace ATL.Complexity.TreeCompile
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open WordPath TreeBuilder PrefixBuildTrace PrefixCompile
local notation "A" => machine k p
local notation "F" => InputFormula k p

theorem lift {s y : PrefixBuilder.State k p} {n : Nat}
    (h : Path (PrefixBuilder.machine k p) B s n y) (z : State k p) (e : view z = s) :
    ∃ r, Path A B z n r ∧ view r = y := by
  induction h generalizing z with
  | refl => exact ⟨z,.refl _,e⟩
  | @step s y n l ok _ ih =>
    subst s
    obtain ⟨r,p,g⟩ := ih (tick z) (tick_eq z)
    exact ⟨r,.step ((halt_eq z).symm.trans l) ((legal_eq z).mp ok) p,g⟩

def initial (b : Image) (f : F) : State k p := .next (reset b) [f]

def run (b : Image) (f : F) (clock : Nat) : Option Image :=
  match execute A clock (initial b f) with
  | .done z => some z
  | _ => none

theorem path (b : Image) (f : F) :
    Path A (f.decode.nodeCount+k+p+5) (initial b f) (cost (Instructions.code f))
      (.done (PrefixAppend.emit (reset b) (Instructions.code f))) := by
  have h := (complete b f).1
  obtain ⟨r,v,e⟩ := lift h (initial b f) (by simp [initial,view,TreeStream.single])
  rw [Instructions.code_length] at v
  cases r <;> simp only [view] at e <;> cases e
  exact v

theorem ready (old : Image) (f : F) (clock : Nat)
    (room : cost (Instructions.code f) ≤ clock) :
    ∃ b, run old f clock = some b ∧ Represents b f ∧ b.size = f.decode.nodeCount ∧
      (∀ j, f.decode.nodeCount ≤ j → PrefixAppend.Same b old j) ∧
      MenuMeter.ticks A clock (initial old f) = cost (Instructions.code f) := by
  have p := path old f
  obtain ⟨_,_,_,rep,_,tail⟩ := complete old f
  refine ⟨_,?_,rep,rep.1.trans (Instructions.code_length f),tail,MenuMeter.measure _ p rfl room⟩
  rw [run,stops p rfl room]

theorem enough (f : F) : cost (Instructions.code f) ≤ bound k f.decode.nodeCount := by
  rw [← Instructions.code_length]
  exact upper _

end ATL.Complexity.TreeCompile
