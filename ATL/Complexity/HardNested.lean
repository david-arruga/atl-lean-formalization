import ATL.Complexity.HardCounter

/-! A bounded tape traversal with an entry test. A zero bound emits
nothing, as required for the lower bits of bit zero. -/
namespace ATL.Complexity.HardNested
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank HardCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardCounter

def each (b : Axis) (R test : Routine) :=
  Control.branch R fun _ => Control.branch (inc b) fun _ => test

def loop (b : Axis) (R test : Routine) :=
  Control.branch test fun stop => if stop then pureFlag true else
    Control.branch (RegisterLoop.untilTrue (each b R test)) fun _ => clear b

variable {b : Axis} {R test : Routine} {limit : Nat} {fields : Nat → Word}
variable (fit : limit < 2^(widthAt c w))
    (check : ∀ j, ∀ u, Live c k w u x j b →
      Call (0 : Position w) (offset c 7 w) test u u (decide (j = limit)) [])
    (emit : ∀ j < limit, ∀ u, Live c k w u x j b →
      Call (0 : Position w) (offset c 7 w) R u u true (fields j))
include fit check emit

theorem suffix (s : Live c k w t x j b) (lt : j < limit) :
    ∃ u, Call I G (RegisterLoop.untilTrue (each b R test)) t u true
      ((List.range' j (limit-j)).flatMap fields) ∧
      Live c k w u x limit b ∧ Change c (slot b) w t u := by
  induction rem : limit-j using Nat.strongRecOn generalizing t j with
  | ind r ih =>
    obtain ⟨v,incRun,mid,F⟩ := increment s (by omega)
    have total := branch (fun _ => Control.branch (inc b) fun _ => test)
      (emit j lt t s) (branch (fun _ => test) incRun (check _ _ mid))
    simp only [List.append_nil] at total
    rw [show r = (limit-(j+1))+1 by omega,List.range'_succ,List.flatMap_cons]
    by_cases hit : j+1 = limit
    · rw [decide_eq_true hit] at total
      rw [show limit-(j+1) = 0 by omega,List.range'_zero,List.flatMap_nil,List.append_nil]
      rw [hit] at mid
      exact ⟨v,last total,mid,F⟩
    · rw [decide_eq_false hit] at total
      obtain ⟨z,tail,done,E⟩ := ih (limit-(j+1)) (by omega) mid (by omega) rfl
      exact ⟨z,more total tail,done,fun q a b => (E q a b).trans (F q a b)⟩

theorem run (s : Live c k w t x 0 b) :
    Call I G (loop b R test) t t true ((List.range limit).flatMap fields) := by
  have start := check 0 t s
  unfold loop
  apply branch (xs := []) _ start
  by_cases h : 0 = limit
  · rw [decide_eq_true h,if_pos rfl,← h,List.range_zero]
    exact quiet (pure_exec true (Nat.le_refl _))
  · rw [decide_eq_false h,if_neg (by decide : ¬ false = true)]
    obtain ⟨u,body,done,F⟩ := suffix fit check emit s (by omega)
    have total := branch (fun _ => clear b) body (reset s done F)
    rw [List.append_nil,Nat.sub_zero,← List.range_eq_range'] at total
    exact total

end ATL.Complexity.HardNested
