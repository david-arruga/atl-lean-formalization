import ATL.Complexity.SATLocalBranch

/-! Local Boolean conditions at one occurrence, including the negations
of the original and of its temporal continuation when generated. -/
namespace ATL.Complexity.SATLocalCases
open Encoding SATQueryTape SATQueryLogic SATLocalRead SATSite SATVirtual SATIntervals
open SATCanvas SATObligation TypeElimination

def opposite := combine (· != ·) (here .negative) (here .plain)
def extra := seq opposite (combine (· != ·) (here .negStep) (here .step))
def neg := combine (· != ·) (here .plain) (visit false)
def disj := seq (combine (· == ·) (here .plain)
  (combine (· || ·) (visit false) (visit true))) opposite
def always := seq (combine (· == ·) (here .plain)
  (combine (· && ·) (visit false) (here .step))) extra
def untilRule := seq (combine (· == ·) (here .plain)
  (combine (· || ·) (visit true) (combine (· && ·) (visit false) (here .step)))) extra

def program {k p : Nat} : InputFormula k p → Proc
  | .neg _ => neg
  | .disj .. => disj
  | .always .. => always
  | .until .. => untilRule
  | _ => opposite

variable {x : FormulaInput} {i : Nat}
local notation "F" => InputFormula x.players x.atoms
local notation "B" => List.length (encodeFormula x)

def checks (x : FormulaInput) (a : Ink) (f : InputFormula x.players x.atoms) :=
  (expansion f).all (fun g => eval (ofTree g) (has x a))

theorem pair {f : F} (a : Ink) (pos : 0 < x.players) (u : At x i f)
    (legal : Kind.negative ∈ kinds (payload f)) :
    Tests opposite i (home x a) (has x a (payload (.neg f)) != has x a (payload f))
      (price B+price B) := by
  have v := query a pos u .plain (by unfold kinds; split <;> simp)
  exact (query a pos u .negative legal).combine (· != ·) v

theorem temporal {f : F} (a : Ink) (pos : 0 < x.players) (u : At x i f)
    (c : Vector Bool x.players) (eq : mask x.players (payload f) = c.toList)
    (legal : kinds (payload f) = [.plain,.negative,.step,.negStep]) :
    Tests (here .step) i (home x a) (has x a (payload (.next c f))) (price B) ∧
    Tests extra i (home x a)
      ((has x a (payload (.neg f)) != has x a (payload f)) &&
       (has x a (payload (.neg (.next c f))) != has x a (payload (.next c f))))
      (4*price B) := by
  have v := query a pos u .step (by simp [legal])
  have n := query a pos u .negStep (by simp [legal])
  simp only [render,eq] at v n
  exact ⟨v,((pair a pos u (by simp [legal])).seq (n.combine (· != ·) v)).raise (by omega)⟩

theorem run {f : F} (a : Ink) (pos : 0 < x.players) (u : At x i f) :
    Tests (program f) i (home x a) (checks x a f) (8*price B) := by
  have root := query a pos u .plain (by unfold kinds; split <;> simp)
  obtain ⟨r,d⟩ := u.2
  cases f with
  | atom _ | next _ _ =>
    have v := pair a pos u (by simp [payload,putTree,kinds])
    simp only [program,checks,expansion,List.all_cons,List.all_nil,ofTree,eval,requests,
      List.map_cons,List.map_nil,accept,Bool.true_and,Bool.and_true]
    exact v.raise (by omega)
  | neg g =>
    obtain ⟨gap,t⟩ := negChild u
    have v := root.combine (· != ·) (SATLocalRead.child a pos u.1 gap false t)
    simp only [program,checks,expansion,List.all_cons,List.all_nil,ofTree,eval,requests,
      List.map_cons,List.map_nil,accept,Bool.and_true]
    exact v.raise (by omega)
  | disj g h =>
    obtain ⟨gap,l,rh⟩ := SATSibling.pair (o := .disj) (f := g) (g := h) (r := r) u.1 d
    have v := (SATLocalRead.child a pos u.1 gap false l).combine (· || ·)
      (SATLocalRead.child a pos u.1 gap true rh)
    have z := (root.combine (· == ·) v).seq (pair a pos u (by simp [payload,putTree,kinds]))
    simp only [program,checks,expansion,List.all_cons,List.all_nil,ofTree,eval,requests,
      List.map_cons,List.map_nil,accept,Bool.and_true]
    exact z.raise (by omega)
  | always c g =>
    obtain ⟨gap,t⟩ := SATSite.child (o := .always c) (f := g) (r := r) u.1 d
    obtain ⟨step,both⟩ := temporal a pos u c (by simp [mask,payload,putTree]) rfl
    have v := (SATLocalRead.child a pos u.1 gap false t).combine (· && ·) step
    simp only [program,checks,expansion,List.all_cons,List.all_nil,ofTree,eval,requests,
      List.map_cons,List.map_nil,accept,Bool.and_true,Bool.true_and]
    exact ((root.combine (· == ·) v).seq both).raise (by omega)
  | «until» c g h =>
    obtain ⟨gap,l,rh⟩ := SATSibling.pair (o := .until c) (f := g) (g := h) (r := r) u.1 d
    obtain ⟨step,both⟩ := temporal a pos u c (by simp [mask,payload,putTree]) rfl
    have v := (SATLocalRead.child a pos u.1 gap true rh).combine (· || ·)
      ((SATLocalRead.child a pos u.1 gap false l).combine (· && ·) step)
    simp only [program,checks,expansion,List.all_cons,List.all_nil,ofTree,eval,requests,
      List.map_cons,List.map_nil,accept,Bool.and_true,Bool.true_and]
    exact ((root.combine (· == ·) v).seq both).raise (by omega)

end ATL.Complexity.SATLocalCases
