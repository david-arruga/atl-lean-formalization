import ATL.Complexity.ATSPromiseDeadline
import ATL.Complexity.ATSPairSATRead

/-! A Boolean output track is converted to the accepting control.
The pair reader runs on the actual binary packet before this program.
Only successful pair reads are needed for the promised comparison. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSStack ATSVerifier.Family

def finish : Program (Option Bool) Unit Bool where
  start := none
  answer := id
  input _ := none
  instruction _ c := (some ((c ()).getD false),fun _ => .stay)

variable {Q K : Type} (P : Program Q K Bool) (out : Unit → Option K)

theorem readBit {x y : State Q K Bool} {l : Nat} {b : Bool}
    (h : P.Path x l y) (ok : P.answer y.control = some true)
    (e : Program.route out [] y.stacks = fun _ => [b]) :
    ∃ z, (P.join finish (fun _ => true) out).Path (Program.before (Option Bool) out x)
      (l+1+1) z ∧ (P.join finish (fun _ => true) out).answer z.control = some b := by
  have t : finish.Path (finish.enter out y.stacks) 1
      (finish.tick (finish.enter out y.stacks)) := .step rfl
  refine ⟨_,P.join_continue finish (fun _ => true) out h ok rfl t,?_⟩
  change finish.answer (finish.tick (finish.enter out y.stacks)).control = _
  unfold Program.enter
  rw [e]
  rfl

def split (w z : Word) (i : Bool) := if i then z else w

def route (wire : K → Option Bool) (k : K) : Option ATSPairSAT.Track :=
  (wire k).map fun b => if b then .source else .word

def raw (i : ATSPairSAT.Track) : Option Unit :=
  match i with
  | .source => some ()
  | _ => none

theorem enter (wire : K → Option Bool) (w z : Word) :
    P.enter (route wire) (ATSPairSAT.state .done 0 z [] w).stacks =
      P.enter wire (split w z) := by
  unfold Program.enter
  congr 1
  funext k
  simp only [Program.route,route]
  rcases wire k with _ | (_ | _) <;> rfl

theorem readPair (wire : K → Option Bool) (w z : Word) {l : Nat}
    {y : State Q K Bool} {b : Bool}
    (h : P.Path (P.enter wire (split w z)) l y) (e : P.answer y.control = some b) :
    let R := ATSPairSAT.reader.join P (fun _ => true) (route wire)
    ∃ t, R.Path (R.enter (Program.mirror (route wire) none raw) (fun _ => pair w z))
      (3*(w.length+1)+1+l) t ∧ R.answer t.control = some b := by
  have r : ATSPairSAT.reader.enter raw (fun _ => pair w z) =
      ATSPairSAT.reader.initial (pair w z) := by
    unfold Program.enter Program.initial
    congr 1
    funext k
    cases k <;> simp [Program.route,raw,ATSPairSAT.reader]
  rw [← enter P wire w z] at h
  have a := ATSPairSAT.reader.join_continue P (fun _ => true) (route wire)
    (ATSPairSAT.on_pair w z) rfl rfl h
  rw [← Program.enter_before _ _ _ _ _ _ _ r] at a
  exact ⟨_,a,e⟩

end ATL.Complexity.ATSPromise
