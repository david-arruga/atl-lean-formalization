import ATL.Complexity.SATDigitAddress

/-! Inspect the two cells straddling a threshold. A zero to the left
means the digit is smaller. A one to the right means it is larger.
Separators handle thresholds zero and w without special control. -/
namespace ATL.Complexity.SATDigitCompare
open SATProfileStrip SATProfileAddress DecisionLink

def read (b : Bool) (dir : Motion) : Machine 3 1 where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if z == .input b then 1 else 2,z,dir⟩

def combine (exactly gt lt : Bool) := if exactly then !gt && !lt else lt
def machine (exactly : Bool) :=
  BooleanLink.machine (combine exactly) (read true .left) (read false .right)

theorem one (s : Tape 1) (i : Int) (b : Bool) (dir : Motion) :
    Call (read b dir) i s 1 (s i == .input b) (i+dir.offset) s := by
  have p := InputCursor.unchanged (M := read b dir) (s := s) (i := i) (p := 0)
    (q := if s i == .input b then 1 else 2) (m := dir) rfl rfl rfl
  exact ⟨_,p,by cases (s i == .input b) <;> simp [read]⟩

variable (ds : List Nat) (w a d : Nat) (ok : ∀ u ∈ ds, u ≤ w) (hit : ds[a]? = some d)
local notation "s" => frame [] [] w ds
local notation "I" => addr [] w a
include ok hit

theorem before (k : Nat) (le : k ≤ w) :
    (s (↑(I+k : Nat)) == .input false) = decide (d < k) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases k with
  | zero => rw [Nat.add_zero,marker [] [] w a ds ok (by omega)]; simp [sep]
  | succ k =>
    rw [show I+k.succ = I+1+k by omega,cell [] [] w a k d ds ok hit (by omega)]
    by_cases h : k < d
    · rw [decide_eq_true h,decide_eq_false (by omega : ¬ d < k.succ)]; rfl
    · rw [decide_eq_false h,decide_eq_true (by omega : d < k.succ)]; rfl

theorem after (k : Nat) (le : k ≤ w) :
    (s (↑(I+k+1 : Nat)) == .input true) = decide (k < d) := by
  by_cases h : k < w
  · rw [show I+k+1 = I+1+k by omega,cell [] [] w a k d ds ok hit h]
    cases decide (k < d) <;> rfl
  · have := ok d (List.mem_of_getElem? hit)
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    have e : I+k+1 = addr [] w (a+1) := by unfold addr; rw [Nat.succ_mul]; omega
    rw [e,marker [] [] w (a+1) ds ok lt,decide_eq_false (by omega : ¬ k < d)]
    rfl

def result (exactly : Bool) (d k : Nat) := if exactly then decide (d = k) else decide (d < k)

theorem call (k : Nat) (le : k ≤ w) (exactly : Bool) :
    Call (machine exactly) (I+k+1 : Nat) s 2 (result exactly d k) (I+k+1 : Nat) s := by
  have p := one s (I+k+1 : Nat) true .left
  have q := one s (I+k : Nat) false .right
  rw [after ds w a d ok hit k le,Motion.offset,
    show (↑(I+k+1 : Nat) : Int)+ -1 = ↑(I+k : Nat) by omega] at p
  rw [before ds w a d ok hit k le,Motion.offset,← Int.natCast_succ] at q
  have z := BooleanLink.call (combine exactly) p q
  have e : combine exactly (decide (k < d)) (decide (d < k)) = result exactly d k := by
    cases exactly
    · rfl
    · apply Bool.eq_iff_iff.mpr; simp [combine,result]; omega
  rw [e] at z
  exact z

end ATL.Complexity.SATDigitCompare
