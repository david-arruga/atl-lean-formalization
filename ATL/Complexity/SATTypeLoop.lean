import ATL.Complexity.SATTypeWriter

/-! Record one bit for every candidate. A false bit denotes a local
rejection and still counts as a successful visit to the counter. -/
namespace ATL.Complexity.SATTypeLoop
open Encoding SATCanvas SATTypeBits SATTableCounter SATMaskTrace SATChoices DecisionLink

def visit := PaintLink.choose SATTypeWriter.machine SATLocalSweep.machine.2
def machine := SATTableLoop.machine visit

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

def domain := SATRowInterface.expand (SATReadRows.output x) B
def keep := SATCandidateTable.keep x.players x.atoms (domain x)
def flags := (masks (dim x)).map (keep x)
def price (n r : Nat) := 8400*(n+5)^7+2*r+2*n+12

theorem node (pos : 0 < x.players) (w v : Word) (len : w.length = dim x) :
    ∃ t ≤ 8400*(B+5)^7+(2*v.length+3),
      Call visit (-3) (tape x w v) t true (-3) (tape x w (v ++ [keep x w])) := by
  obtain ⟨_,le,p⟩ := SATLocalFilter.call x pos w (bits v) len
  exact ⟨_,Nat.add_le_add_right (Nat.le_trans le (SATLocalFilter.bound B)) _,
    PaintLink.call SATTypeWriter.machine p (SATTypeWriter.call x w v _)⟩

theorem run (pos : 0 < x.players) {w u : Word} {ws : List Word}
    (h : Trace w ws true u) (len : ∀ z ∈ ws, z.length = dim x)
    (v : Word) (cap : v.length+ws.length ≤ 2^(dim x)) :
    ∃ t, t+1 ≤ ws.length*price B (2^(dim x)) ∧ Call machine (-3) (tape x w v)
      t true (-3) (tape x u (v ++ ws.map (keep x))) := by
  generalize eq : true = c at h
  induction h generalizing v with
  | @last w c u e =>
    obtain ⟨_,le,p⟩ := node x pos w v (len w (by simp))
    have q := SATTableCounter.call x w (bits (v ++ [keep x w])) (len w (by simp))
    rw [e,← eq] at q
    rw [← eq]
    refine ⟨_,?_,DecisionCycle.done p q⟩
    simp only [List.length_cons,List.length_nil] at cap ⊢
    unfold price
    omega
  | @more w z ws c u e _ ih =>
    obtain ⟨_,le,p⟩ := node x pos w v (len w (by simp))
    have q := SATTableCounter.call x w (bits (v ++ [keep x w])) (len w (by simp))
    rw [e] at q
    rw [List.length_cons] at cap
    obtain ⟨_,ht,d⟩ := ih (fun y hy => len y (List.mem_cons_of_mem _ hy))
      (v ++ [keep x w]) (by simp; omega) eq
    rw [List.append_assoc,List.singleton_append] at d
    refine ⟨_,?_,DecisionCycle.again p q d⟩
    rw [List.length_cons,Nat.succ_mul ws.length]
    unfold price at ht ⊢
    omega

theorem enumerate (pos : 0 < x.players) :
    ∃ t ≤ 2^(dim x)*price B (2^(dim x)), Call machine (-3) (start x)
      t true (-3) (tape x (zero (dim x)) (flags x)) := by
  obtain ⟨t,le,path⟩ := run x pos (full (dim x)) (fun _ m => width m) [] (by simp [count])
  rw [count] at le
  rw [tape,nil,SATTableCounter.initial,List.nil_append] at path
  exact ⟨t,by omega,path⟩

end ATL.Complexity.SATTypeLoop
