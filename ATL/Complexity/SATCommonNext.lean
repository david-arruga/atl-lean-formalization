import ATL.Complexity.SATCommonGuard

/-! Compile all ordered pairs for a fixed slot count. All scans share
the same input snapshot. The number of players remains unrestricted. -/
namespace ATL.Complexity.SATCommonNext
open Encoding SATSlotLogic SATCommonGuard SATCommonVotes SATCommonPairs SATLive
open SATChildView DecisionSeq TypeElimination.Voting

def sequence {α : Type} (f : α → Test) : List α → Test
  | [] => ⟨_,stop SATChildView.width true⟩
  | a :: xs => combine (· && ·) (f a) (sequence f xs)

theorem run {α : Type} (f : α → Test) (xs : List α) (s : DecisionLink.Tape SATChildView.width)
    (b : α → Bool) (C : Nat) (each : ∀ a, Runs (f a) (-3) s (b a) C) :
    Runs (sequence f xs) (-3) s (xs.all b) (xs.length*C) := by
  induction xs with
  | nil => exact ⟨0,by omega,stopped ..⟩
  | cons a xs ih =>
    rw [sequence,List.all_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (each a).combine (· && ·) ih

def scan (i j : Nat) : Test := ⟨_,SATSlotScan.machine (programs i j)⟩
def matrix (m : Nat) (F : Nat → Nat → Test) := sequence (fun i : Fin m =>
  sequence (fun j : Fin m => F i.val j.val) (List.finRange m)) (List.finRange m)
def machine (m : Nat) := matrix m scan

theorem matrix_call (m : Nat) (F : Nat → Nat → Test) (s : DecisionLink.Tape SATChildView.width)
    (test : Fin m → Fin m → Bool) (C : Nat)
    (each : ∀ i j : Fin m, Runs (F i.val j.val) (-3) s (test i j) C) :
    Runs (matrix m F) (-3) s
      ((List.finRange m).all fun i => (List.finRange m).all (test i)) (m*(m*C)) := by
  let ids := List.finRange m
  have row (i : Fin m) := run (fun j : Fin m => F i.val j.val) ids s (test i) C (each i)
  have path := run (fun i : Fin m => sequence (fun j : Fin m => F i.val j.val) ids) ids s
    (fun i => ids.all (test i)) _ row
  rw [show ids.length = m from List.length_finRange] at path
  exact path

def cost (m b : Nat) := m*(m*budget b m)

theorem call (m : Nat) (x : FormulaInput) (pos : 0 < x.players)
    (size : (slots x.tree).length = m) (h : Common x)
    (v : Word) (reach : SATBankLoop.Reachable x v) :
    SATPairChecks.NextTest (machine m).2 x v (cost m (encodeFormula x).length) := by
  subst m
  intro d p k cur
  let s := SATChildView.clean (SATBankTape.atRow x p v d)
  let ids := List.finRange (slots x.tree).length
  let test := tested x (rows x v)[k.val] (rows x v)
  let c := budget (encodeFormula x).length (slots x.tree).length
  have one (i j : SATSlotCoverage.Index x) :
      Runs (scan i.val j.val) (-3) s (test i j) c :=
    SATCommonGuard.call x i j h pos _ i.isLt j.isLt v p d reach k cur
  have path := matrix_call _ scan s test c one
  have eq : (ids.all fun i => ids.all (test i)) = SATLiveChecks.next x v k := by
    apply Bool.eq_iff_iff.mpr
    rw [SATLiveChecks.next,all_pairs x _ _ h]
    simp [ids,List.all_eq_true,test]
  unfold ids at eq
  rw [eq] at path
  exact path

end ATL.Complexity.SATCommonNext
