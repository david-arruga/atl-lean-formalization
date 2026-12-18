import ATL.Complexity.ExactRound

/-! Enter from the indexed end blank. Rewind, process the complete
header, then seek the end once more to begin packing. -/
namespace ATL.Complexity.ExactPasses
open Encoding Instructions ExactControl ExactLayout ExactSweep ExactReturn ExactCommit TickPath
variable {k p : Nat}

def stage (f : InputFormula k p) (xs ys : List (Fin k)) :=
  line (field f.mentions xs ys) (code f)

theorem loop (f : InputFormula k p) (xs ys : List (Fin k)) :
    let a := stage f xs ys
    let b := stage f (xs ++ ys) []
    a.length = b.length ∧ Path machine (start 16 a)
      (ys.length*(2*a.length+6)) (start 16 b) := by
  induction ys generalizing xs with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.zero_mul]
    exact ⟨trivial,.refl _⟩
  | cons i ys ih =>
    obtain ⟨len,t⟩ := ExactRound.round xs i ys f
    obtain ⟨l,u⟩ := ih (xs ++ [i])
    intro a b
    change a.length = (stage f (xs ++ [i]) ys).length at len
    rw [List.append_assoc,List.singleton_append] at l u
    rw [← len] at u
    refine ⟨len.trans l,?_⟩
    change Path machine _ (a.length+((stage f (xs ++ [i]) ys).length+6)) _ at t
    rw [len.symm] at t
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have eq : a.length+(a.length+6) = 2*a.length+6 := by omega
    rw [eq] at t
    exact join t u

theorem beginPass (x : FormulaInput) :
    let w := ExactInput.initial x
    Path machine (stop machine.start w) (w.length+6) (start 16 w) := by
  intro w
  have e : w.map (commit false) = w := by
    apply row
    intro v
    simp [field,Function.comp_def,show ∀ b, commit false (.input b) = .input b from fun _ => rfl]
  have ok : .blank ∉ w.map (commit false) := by rw [e]; exact clean _ _ _ _
  have t := home false w ok
  rw [e] at t
  rw [show w.length+6 = 1+(w.length+5) by omega]
  exact join (TapeSweep.back [] (by simp) rfl rfl) t

theorem seek (w : Strip21) (ok : .blank ∉ w) : Go 17 w w 17 := by
  induction w with
  | nil => exact nil _
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at ok
    apply cons rfl _ (ih ok.2)
    cases x with
    | blank => exact (ok.1 rfl).elim
    | _ => rfl

theorem finish (h : Fin k → Bool) (xs : List (Fin k)) (ops : List (Op k p)) :
    let w := line (field h xs []) ops
    Path machine (start 16 w) w.length (stop 17 w) := by
  intro w
  have ok := clean h xs [] ops
  simp only [line,List.mem_append,List.mem_cons,not_or] at ok
  have t := append (ExactRound.header h xs) (cons (x := .input false)
    (y := .input false) (p := 16) rfl rfl (seek _ ok.2.2))
  simp only [w,line,field,List.map_nil,List.append_nil] at *
  exact t _ _

end ATL.Complexity.ExactPasses
