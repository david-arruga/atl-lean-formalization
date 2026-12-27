import ATL.Complexity.ATSPairSATRead
import ATL.Complexity.ATSReplaySATRuns

/-! Feed the two SAT question tracks and one certificate track.
Every transfer is a single control change after the reader has
already populated the mirrors. The SAT leaf discards certificate
bits beyond the query length. -/
namespace ATL.Complexity.ATSPairSAT
open Encoding ATSStack ATSVerifier.Family

def wire (k : ATSReplaySAT.K) : Option Track :=
  match ATSReplaySAT.init k with
  | none => none
  | some false => some .word
  | some true => some .source

def program := reader.join ATSReplaySAT.program (fun _ => true) wire

def check (u : Word) : Bool :=
  match splitPair u with
  | none => false
  | some (w,z) => (ATSSAT.check w (z.take w.length)).out

def language : Language := fun u => check u = true

theorem check_pair (w z : Word) :
    check (pair w z) = (ATSSAT.check w (z.take w.length)).out := by
  rw [check,split_pair]

theorem loaded (w z : Word) :
    ATSReplaySAT.program.enter wire (state .done 0 z [] w).stacks = ATSReplaySAT.entry w z := by
  simp only [Program.enter,ATSReplaySAT.entry]
  congr 1
  funext k
  simp only [Program.route,wire]
  cases ATSReplaySAT.init k with
  | none => rfl
  | some b => cases b <;> rfl

theorem checks_pair (w z : Word) :
    ∃ t ≤ 3*(w.length+1)+1+64*(w.length+1)^2,
      program.observe (pair w z) t = some (check (pair w z)) := by
  obtain ⟨i,l,e⟩ := ATSReplaySAT.answer w z
  have p := reader.join_continue ATSReplaySAT.program (fun _ => true) wire (on_pair w z)
    rfl rfl (show ATSReplaySAT.program.Path
      (ATSReplaySAT.program.enter wire (state .done 0 z [] w).stacks)
      (64*(w.length+1)^2) (ATSReplaySAT.program.runFrom (ATSReplaySAT.entry w z) i)
      from ⟨i,l,by rw [loaded]⟩)
  rw [← Program.join_initial] at p
  obtain ⟨t,h,g⟩ := p
  rw [Program.runFrom_initial] at g
  refine ⟨t,h,?_⟩
  rw [Program.observe,program,g,check_pair]
  exact e

theorem rejects_failure (u : Word) (e : splitPair u = none) :
    ∃ t ≤ u.length+1, program.observe u t = some false := by
  obtain ⟨y,h,g⟩ := on_failure u e
  have p := reader.join_path ATSReplaySAT.program (fun _ => true) wire h
  rw [← Program.join_initial] at p
  obtain ⟨t,l,j⟩ := p
  rw [Program.runFrom_initial] at j
  refine ⟨t,l,?_⟩
  rw [Program.observe,program,j]
  change Program.stopOrPass (fun _ => true) y.control (reader.answer y.control) = _
  rw [g]
  rfl

end ATL.Complexity.ATSPairSAT
