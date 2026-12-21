import ATL.Complexity.NestedAddress

/-! A nested scan can dispatch each inner group on equality with
the saved index. The excluded endpoint is never dispatched. -/
namespace ATL.Complexity.NestedAddress
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop Encoding
variable {n a k c m j : Nat} {w : Word} {t u : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
local notation "P" => offset c 6 w

variable {R : Routine} {B : Routine} {L : Nat} {fields : Fin L → Word}

def Emits (c k : Nat) (w : Word) (R : Bool → Routine) (m : Nat) (fields : Fin L → Word) :=
  ∀ (i : Fin L) (x : Tape), Bank c k w x i.val →
    Call (0 : Position w) (offset c 5 w) (R (decide (m = i.val))) x x true (fields i)

def next (B : Routine) := RootLoop.each (pureFlag true) B

def Groups (c k : Nat) (w : Word) (R : Routine) (m : Nat) (fields : Fin L → Word) :=
  ∀ (i : Fin L) (x : Tape), Saved c k w x i.val m →
    Call (0 : Position w) (offset c 6 w) R x x true (fields i)

def bodyCode (R : Routine) (B : Routine) :=
  Control.branch R (fun _ => (next B).farther)

theorem advance (emit : Groups c k w R m fields) (bound : RootLoop.Boundary c k w B L)
    (s : Saved c k w t j m) (lt : j < L) :
    ∃ v, Call I P (bodyCode R B) t v (decide (j+1 = L)) (fields ⟨j,lt⟩) ∧
      Saved c k w v (j+1) m ∧ RootLoop.Frame c w t v := by
  have home := s.valid.neighbours 5 (by decide)
  have out := emit ⟨j,lt⟩ t s
  have none : RootLoop.Emits c k w (pureFlag true) (fun _ : Fin L => []) :=
    fun _ _ _ => quiet (pure_exec true (Nat.le_refl J))
  obtain ⟨v,inc,bank,fr⟩ := RootLoop.step_with none bound s.bank lt
  have valid : Valid c 7 w v := by
    intro x h
    by_cases eq : x = 4
    · exact bank.valid x (by omega)
    obtain ⟨ds,len,old⟩ := s.valid x h
    exact ⟨ds,len,fr.other eq eq len old⟩
  obtain ⟨xs,sz,stored,val⟩ := s.outer
  have outer := fr.other (by decide) (by decide) sz stored
  have all := branch (fun _ => (next B).farther) out
    (farther home (valid.neighbours 5 (by decide)) inc)
  simp only [List.append_nil] at all
  exact ⟨v,all,⟨bank,valid,_,sz,outer,val⟩,fr⟩

theorem suffix (emit : Groups c k w R m fields) (bound : RootLoop.Boundary c k w B L)
    (s : Saved c k w t j m) (lt : j < L) :
    ∃ v, Call I P (RegisterLoop.untilTrue (bodyCode R B)) t v true
      (((List.finRange L).drop j).flatMap fields) ∧
      Saved c k w v L m ∧ RootLoop.Frame c w t v := by
  induction rem : L-j using Nat.strongRecOn generalizing t j with
  | ind r ih =>
    obtain ⟨v,run,mid,F⟩ := advance emit bound s lt
    have hj : j < (List.finRange L).length := by rw [List.length_finRange]; exact lt
    rw [List.drop_eq_getElem_cons hj,List.flatMap_cons,List.getElem_finRange]
    by_cases hit : j+1 = L
    · rw [decide_eq_true hit] at run
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange,hit]; exact Nat.le_refl _),
        List.flatMap_nil,List.append_nil]
      rw [hit] at mid
      exact ⟨v,last run,mid,F⟩
    · rw [decide_eq_false hit] at run
      obtain ⟨z,tail,done,fr⟩ := ih (L-(j+1)) (by omega) mid
        (show j+1 < L by omega) rfl
      exact ⟨z,more run tail,done,fun x a b => (fr x a b).trans (F x a b)⟩

def scan (R : Routine) (B : Routine) :=
  Control.branch (RegisterLoop.untilTrue (bodyCode R B)) (fun _ => RootLoop.clear.farther)

theorem scan_run (emit : Groups c k w R m fields) (bound : RootLoop.Boundary c k w B L)
    (s : Saved c k w t 0 m) :
    Call I P (scan R B) t t true ((List.finRange L).flatMap fields) := by
  obtain ⟨v,loop,done,F⟩ := suffix emit bound s bound.pos
  have reset := RootLoop.clearing done.bank.valid
  have eq : RegisterLoop.cleared c 4 w v = t := by
    funext x
    have old := RootTarget.zero_slot s.bank.address
    by_cases out : Transfer.Outside G W x
    · obtain ⟨xs,len,stored,_⟩ := done.bank.address
      exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F x out out)
    · exact PreservingAdd.agree_digits old (RegisterLoop.cleared_target _ _ _ _)
        (by rwa [Multiply.cleared,List.length_replicate])
  rw [eq] at reset
  have full := branch (fun _ => RootLoop.clear.farther) loop
    (farther (done.valid.neighbours 5 (by decide)) (s.valid.neighbours 5 (by decide)) reset)
  rw [List.append_nil,List.drop_zero] at full
  exact full

def dispatch (arm : Bool → Routine) := Control.branch check (fun b => (arm b).farther)

theorem dispatch_run {arm : Bool → Routine} (emit : Emits c k w arm m fields) :
    Groups c k w (dispatch arm) m fields := by
  intro i x s
  have home := s.valid.neighbours 5 (by decide)
  exact branch (fun b => (arm b).farther) (equal s)
    (farther home home (emit i x s.bank))

def walk (R : Bool → Routine) (B : Routine) :=
  Control.branch save (fun _ => Control.branch (scan (dispatch R) B) (fun _ => restore))

theorem walk_run {R : Bool → Routine} (emit : Emits c k w R m fields) (bound : RootLoop.Boundary c k w B L)
    (s : Saved c k w t m 0) :
    Call I P (walk R B) t t true ((List.finRange L).flatMap fields) := by
  obtain ⟨u,one,h,fr⟩ := save_run s
  have two := branch (fun _ => restore) (scan_run (dispatch_run emit) bound h) (restore_run s h fr)
  rw [List.append_nil] at two
  exact branch (fun _ => Control.branch (scan (dispatch R) B) (fun _ => restore)) one two

end ATL.Complexity.NestedAddress
