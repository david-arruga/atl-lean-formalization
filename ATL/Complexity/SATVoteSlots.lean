import ATL.Complexity.SATLiveChecks
import ATL.Complexity.SATMatching

/-! Ordered next requests over the compiled closure. -/
local instance slotBEq {n p : Nat} : BEq (ATL.TypeElimination.Voting.Slot n p) := ⟨fun a b => decide (a = b)⟩
local instance slotLaw {n p : Nat} : LawfulBEq (ATL.TypeElimination.Voting.Slot n p) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl
namespace ATL.Complexity.SATVoteSlots
open Encoding SATIntervals TypeElimination TypeElimination.Voting

variable {n p : Nat}

def code (s : Slot n p) := payload (.next s.1 s.2)
def extract (xs : List Word) :=
  (xs.filter fun w => w.take 3 == [false,true,true]).eraseDups

def owner (n : Nat) (w : Word) := (w.drop 3).take n
def body (n : Nat) (w : Word) := w.drop (3+n)
def negate (w : Word) := false :: false :: true :: w
def flipBody (w : Word) := if w.take 3 == [false,false,true] then w.drop 3 else negate w

theorem fields (s : Slot n p) :
    owner n (code s) = s.1.toList ∧ body n (code s) = payload s.2 := by
  simp [owner,body,code,payload,putTree,Nat.add_comm 3 n,List.drop_succ_cons]

theorem flip (f : InputFormula n p) : flipBody (payload f) = payload (opposite f) := by
  cases f <;> rfl

theorem unique (xs : List (Slot n p)) :
    (xs.map code).eraseDups = xs.eraseDups.map code := by
  match xs with
  | [] => rfl
  | s :: ss =>
    have e : ((fun b => !(b == code s)) ∘ code) = (fun g => !(g == s)) := by
      funext g
      apply Bool.eq_iff_iff.mpr
      cases g; cases s
      simp [code,payload_inj]
    rw [List.map_cons,List.eraseDups_cons,List.filter_map,e,List.eraseDups_cons,
      List.map_cons,unique]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem ordered (f : InputFormula n p) :
    extract ((closure f).map payload) = (slots f).map code := by
  let get : InputFormula n p → Option (Slot n p) := fun a => match a with
    | .next c b => some (c,b)
    | _ => none
  have eq : slots f = ((closure f).filterMap get).eraseDups := by
    unfold slots
    generalize closure f = xs
    apply congrArg List.eraseDups
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> first | exact ih | exact congrArg (List.cons _) ih
  rw [extract,eq,← unique]
  apply congrArg List.eraseDups
  generalize closure f = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> first | exact ih | exact congrArg (List.cons _) ih

theorem compiled (x : FormulaInput) :
    extract (SATRowInterface.expand (SATReadRows.output x) (encodeFormula x).length) =
      (slots x.tree).map code := by rw [SATRowInterface.expands,ordered]

end ATL.Complexity.SATVoteSlots
