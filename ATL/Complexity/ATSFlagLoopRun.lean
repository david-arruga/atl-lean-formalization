import ATL.Complexity.ATSFlagLoopCall

/-! Uniform cost per iteration. No body run is needed when the
index range is empty. The resulting blocks are in ascending order. -/
namespace ATL.Complexity.ATSRetained.Loop
open Encoding ATSStack ATSPrintIndex
variable {Q K : Type} [Listing K] (P : Program Q K Bool) (index : K → Bool)
  (out : Option K)
local notation "walk" => Program.Path (machine P index out)

def Ready (P : Program Q K Bool) (out : Option K) (l t : Nat)
    (s : Stacks K Bool) (v : Word) : Prop :=
  Fits s l ∧ ∃ y, P.Path ⟨P.start,s⟩ t y ∧ P.answer y.control = some true ∧
    read out y.stacks = v.reverse

theorem once {l t : Nat} {s : Stacks K Bool} {v : Word} (h : Ready P out l t s v)
    (n : Nat) (r : Word) :
    walk (atPhase .save n r s nils nils) (3*l+2*t+4)
      (atPhase .test n (v ++ r) s nils nils) := by
  obtain ⟨fit,y,⟨i,le,eq⟩,yes,res⟩ := h
  have work := runFits P (⟨P.start,s⟩ : State Q K Bool) fit i
  have run := call P index out n s r i ⟨P.start,s⟩
  rw [eq] at work run
  have d := drain P index out n s r _ _ work
  rw [res,List.reverse_reverse] at d
  exact ((((prepare P index out n r l s fit).trans run).trans
    (leave P index out n s r y yes)).trans d).mono (by omega)

def bank (index : K → Bool) (s : Stacks K Bool) (i : Nat) : Stacks K Bool :=
  fun k => if index k then unary i else s k

def point (index : K → Bool) (s : Stacks K Bool) (i : Nat) (r : Word) :
    State (Phase Q) (Port K) Bool := atPhase .test i r (bank index s i) nils nils

theorem beginCall (s : Stacks K Bool) (i : Nat) (r : Word) :
    walk (point index s (i+1) r) 1 (atPhase .save i r (bank index s i) nils nils) := by
  apply Program.Path.step
  apply congrArg (State.mk (Phase.save (Q:=Q)))
  funext k
  cases k with
  | src j =>
    change (if index j then Op.pop else Op.stay).act (bank index s (i+1) j) = bank index s i j
    unfold bank
    cases index j <;> rfl
  | _ => rfl

theorem run (s : Stacks K Bool) (f : Nat → Word) (l t n : Nat)
    (h : ∀ i, i < n → Ready P out l t (bank index s i) (f i)) (r : Word) :
    walk (point index s n r) (n*(3*l+2*t+5)+1)
      (atPhase .done 0 (((List.range n).flatMap f) ++ r) (bank index s 0) nils nils) := by
  induction n generalizing r with
  | zero =>
    rw [Nat.zero_mul]
    exact .step (congrArg (State.mk _) (by funext k; cases k <;> rfl))
  | succ n ih =>
    have step := beginCall P index out s n r
    have body := once P index out (h n (by omega)) n r
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      Nat.succ_mul]
    exact ((step.trans body).trans (ih (fun i a => h i (by omega)) _)).mono (by omega)

end ATL.Complexity.ATSRetained.Loop
