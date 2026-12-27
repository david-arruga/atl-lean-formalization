import ATL.Complexity.PortOutput
import ATL.Complexity.ATSOrdinarySimulation
import ATL.Complexity.ATSStackSimulation

/-! Feed an ordinary decision machine from the output of one timed
transducer. The input is wired from time zero. Joining programs mirrors
the output tracks throughout, paying the transfer, reversal and load. -/
namespace ATL.Complexity.StackPort
open Encoding ATSStack ATSRetained
variable {n a r b : Nat} (T : Transducer n a) (M : Machine r b)

def load := {program T with input := fun k => (link k).map fun _ => id}

theorem loaded (w : Word) (t : Nat) :
    (load T).run w t = (program T).runFrom (start T w) t := by
  induction t with
  | zero =>
    rw [Program.run,Program.runFrom]
    unfold Program.initial start Program.enter
    congr 1
    funext k
    rcases k with (_|_) | _ | _ <;> simp [load,link,Program.route]
  | succ t ih => rw [Program.run,ih,Program.runFrom]; rfl

def rewind (i : Bool) : Option (Track a) :=
  if i then none else some (.inr (.inr ()))

def forward := (load T).join turn (fun _ => true) rewind

theorem forwarded {w : Word} {t : Nat} (h : T.FirstHalt w t) :
    ∃ y, (forward T).Path ((forward T).initial w) (t+1+(t+1)) y ∧
      (forward T).answer y.control = some true ∧ y.stacks (.inr true) = T.output w t := by
  let x := (load T).run w t
  have p : (load T).Path ((load T).initial w) t x :=
    ⟨_,Nat.le_refl _,Program.runFrom_initial ..⟩
  have g : (load T).answer x.control = some true ∧
      x.stacks (.inr (.inr ())) = (T.output w t).reverse := by
    dsimp only [x]
    rw [loaded]
    exact finish T h
  have enter : turn.enter rewind x.stacks = reverseState false (T.output w t).reverse [] := by
    unfold Program.enter reverseState
    congr 1
    funext i
    cases i
    · exact g.2
    · rfl
  have q : turn.Path (turn.enter rewind x.stacks) (t+1) (reverseState true [] (T.output w t)) := by
    rw [enter]
    have v := turnPath (T.output w t).reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at v
    exact v.mono (Nat.succ_le_succ (T.output_length w t))
  rw [forward,Program.join_initial]
  exact ⟨_,(load T).join_continue turn (fun _ => true) rewind p g.1 rfl q,rfl,rfl⟩

def takeWord (j : Ordinary.Track b) : Option (Track a ⊕ Bool) :=
  if j.1 then some (.inr true) else none

def decideOutput := (forward T).join (Ordinary.program M) (fun _ => true) takeWord

theorem feed (s : Stacks (Track a ⊕ Bool) Bool) :
    (Ordinary.program M).enter takeWord s = (Ordinary.program M).initial (s (.inr true)) := by
  simp only [Program.enter,Program.initial,Ordinary.program]
  congr 1
  funext j
  cases h : j.1 <;> simp [Program.route,takeWord,h]

theorem observe {w : Word} {t : Nat} (h : T.FirstHalt w t) (u : Nat) :
    ∃ i ≤ t+1+(t+1)+1+(u+1), (decideOutput T M).observe w i = M.observe (T.output w t) u := by
  obtain ⟨x,p,ok,e⟩ := forwarded T h
  have q : (Ordinary.program M).Path ((Ordinary.program M).enter takeWord x.stacks)
      (u+1) ((Ordinary.program M).run (T.output w t) (u+1)) := by
    rw [feed,e]
    exact ⟨_,Nat.le_refl _,Program.runFrom_initial ..⟩
  obtain ⟨i,le,eq⟩ := (forward T).join_continue (Ordinary.program M) (fun _ => true)
    takeWord p ok rfl q
  refine ⟨i,le,?_⟩
  rw [Program.observe,← Program.runFrom_initial,decideOutput,Program.join_initial,eq]
  exact Ordinary.observe M _ _

end ATL.Complexity.StackPort
