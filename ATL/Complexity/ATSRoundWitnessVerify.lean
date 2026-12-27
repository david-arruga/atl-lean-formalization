import ATL.Complexity.ATSRoundWitnessRun
import ATL.Complexity.ATSOrdinarySimulation

/-! Run the original machine on the concatenated word exactly when
the two length checks succeed. The ordinary simulation uses a single
loading step and copies of the final output track. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack
variable {n a : Nat} (M : Machine n a) (k : Nat)

def link (i : Ordinary.Track a) : Option Track := if i.1 then some out else none

def verifier := (front k).join (Ordinary.program M) (fun _ => true) link

def start (u z : Word) :=
  Program.before (Ordinary.Control n a) (link (a:=a)) (entry k u z)

theorem feed (s : Stacks Track Bool) :
    (Ordinary.program M).enter link s = (Ordinary.program M).initial (s out) := by
  simp only [Program.enter,Program.initial,Ordinary.program]
  congr 1
  funext i
  cases h : i.1 <;> simp [Program.route,link,h]

def verifyClock (k d n m : Nat) := frontClock k n m + 1 + ((n+m+2)^d+1)

theorem verify {V : Language} {d : Nat} (dec : M.DecidesWithin V (fun i => (i+2)^d))
    (u z : Word) :
    ∃ y b, (verifier M k).Path (start (n:=n) (a:=a) k u z)
      (verifyClock k d u.length z.length) y ∧
      (verifier M k).answer y.control = some b ∧ (b = true ↔ Valid k u z ∧ V (u ++ z)) := by
  obtain ⟨x,p,r⟩ := runs k u z
  rcases r with ⟨v,h,e⟩ | ⟨v,h⟩
  · obtain ⟨i,l,b,t,g⟩ := dec (u ++ z)
    rw [List.length_append] at l
    have q : (Ordinary.program M).Path ((Ordinary.program M).enter link x.stacks)
        ((u.length+z.length+2)^d+1) ((Ordinary.program M).run (u ++ z) (i+1)) := by
      rw [feed,e]
      exact ⟨_,Nat.succ_le_succ l,Program.runFrom_initial ..⟩
    have a := (front k).join_continue (Ordinary.program M) (fun _ => true) link p h rfl q
    refine ⟨_,b,a,?_,by simp [v,g]⟩
    exact (Ordinary.observe M (u ++ z) i).trans t.1
  · have a := (front k).join_path (Ordinary.program M) (fun _ => true) link p
    refine ⟨_,false,a.mono (by unfold verifyClock; omega),?_,by simp [v]⟩
    change Program.stopOrPass (fun _ => true) x.control ((front k).answer x.control) = _
    rw [h]
    rfl

end ATL.Complexity.ATSRoundWitness
