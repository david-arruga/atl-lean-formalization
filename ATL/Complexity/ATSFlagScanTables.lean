import ATL.Complexity.ATSFlagScan

/-! The two tables can be supplied solely by nested traversals of the
named states, agents, actions and candidate states. In particular a
sink of the clause reduction still gets one flag per candidate. Its
unique true flag compares the clause and the three pattern bits. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSPrintIndex
variable {m n p : Nat}

theorem visit_map {α : Type} (f : α → Bool) (xs : List α) (i : Nat) :
    Flat.visit id (xs.map f) i = Flat.visit f xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,Flat.visit_cons,Flat.visit_cons,ih]
    rfl

namespace One
open ATSClauses

def same : State n → State n → Bool
  | none,none => true
  | some (j,b),some (l,c) => j == l && (List.finRange 3).all (fun i => b i == c i)
  | _,_ => false

theorem same_iff (s t : State n) : same s t = true ↔ s = t := by
  rcases s with _ | ⟨j,b⟩ <;> rcases t with _ | ⟨l,c⟩ <;> simp [same]
  exact fun _ => ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem one (s : State n) (xs : List (State n)) (h : xs.Nodup) (hs : s ∈ xs) :
    xs.filter (same s) = [s] := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    by_cases e : s = t
    · subst t
      have u : xs.filter (same s) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz h' => h.1 ((same_iff _ _).mp h' ▸ hz))
      rw [if_pos ((same_iff _ _).mpr rfl),u]
    · rw [if_neg (fun eq => e ((same_iff _ _).mp eq))]
      exact ih h.2 ((List.mem_cons.mp hs).resolve_left e)

variable (x : Instance m n) (s : State n) (a : Player m) (v : Action n a)

def test : State n → Bool :=
  match s with
  | none => bit x a v
  | some _ => same s

theorem selected : (states n).filter (test x s a v) = list x s a v := by
  cases s with
  | none => rfl
  | some z => exact one _ _ (states_nodup n) (all_states (some z))

def choices := (states n).map (test x s a v)
def moves := (actions n a).map (choices x s a)
def line : Row := ⟨[label x s],(players m).map (moves x s)⟩

theorem choices_eq :
    Flat.visit id (choices x s a v) 0 = Flat.ClauseScan.members x s a v (encode s).val := by
  rw [choices,visit_map,← Flat.select _ _ encode (Emit.points_data n),selected]
  exact Flat.ClauseScan.members_eq x s a v

theorem moves_eq :
    showMenu (moves x s a) = Flat.ClauseScan.agent x s a (encode s).val := by
  simp only [showMenu,moves,List.flatMap_map,showAction,choices_eq,Flat.ClauseScan.agent]

theorem line_eq : showRow (line x s) = Flat.ClauseScan.line x s (encode s).val := by
  simp only [showRow,line,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_map,moves_eq,Flat.ClauseScan.line]

end One

def clause (x : ATSClauses.Instance m n) := (ATSClauses.states n).map (One.line x)

theorem clause_eq (x : ATSClauses.Instance m n) :
    render (clause x) = tableInput (ATSClauses.row x) := by
  have e := Flat.enumerate (ATSClauses.states n)
  change (ATSClauses.Emit.points n).map _ = _ at e
  rw [ATSClauses.Emit.points_data,List.map_map] at e
  rw [Flat.ClauseScan.exact_stream,Flat.ClauseScan.produce,← e]
  simp only [render,clause,List.flatMap_map,One.line_eq]
  rfl

namespace Seq
open ATSSNSAT
variable (x : Instance m n p) (s : State n p) (a : Player m p) (v : Action n a)

def choices := (states n p).map (allowed x s a v)
def moves := (actions n a).map (choices x s a)
def line : Row := ⟨[label x s 0,label x s 1],(players m p).map (moves x s)⟩

theorem moves_eq :
    showMenu (moves x s a) = Flat.SequentialScan.agent x s a := by
  simp only [showMenu,moves,List.flatMap_map,showAction,choices,visit_map,Flat.SequentialScan.agent]

theorem line_eq : showRow (line x s) = Flat.SequentialScan.line x s := by
  simp only [showRow,line,List.flatMap_map,moves_eq,Flat.SequentialScan.line]

end Seq

def sequential (x : ATSSNSAT.Instance m n p) := (ATSSNSAT.states n p).map (Seq.line x)

theorem sequential_eq (x : ATSSNSAT.Instance m n p) :
    render (sequential x) = tableInput (ATSSNSAT.directory x).row := by
  rw [Flat.SequentialScan.exact_stream,Flat.SequentialScan.produce]
  simp only [render,sequential,List.flatMap_map,Seq.line_eq]

end ATL.Complexity.ATSFlagScan
