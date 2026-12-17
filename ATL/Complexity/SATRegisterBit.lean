import ATL.Complexity.SATRegisterOffset

/-! Read a bit at offset 3+k from a constructor and return to it.
The offset k is supplied on the child track. -/
namespace ATL.Complexity.SATRegisterBit
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterPins SATRegisterEqual
open SATChildView SATSlotLogic DecisionLink DecisionSeq

def bit : Machine 3 alphabet where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if value z == .input true then 1 else 2,z,.stay⟩

def cleanup := liftPins (follow (SATClear.erase .left) (SATClear.erase .firstEnd))
def query {n : Nat} (op : Machine n alphabet) : Test := ⟨_,follow setup (follow SATRankReturn.jump
  (follow SATRegisterOffset.walk
    (BooleanLink.machine (fun y _ => y) (liftPins op) cleanup)))⟩
def machine := query bit
def clock (n : Nat) := (n+1)*(8*n+39)+6*n+36

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterTape.tape x a b

theorem read (p : Pins) (j : Nat) (lt : j < B) :
    Call (liftPins bit) j (T p) 1 (encodeFormula x)[j] j (T p) := by
  apply lift_call
  have v := InputCursor.unchanged (M := bit) (i := j) (s := store p (SATIndex.result x))
    (p := 0) (q := if (encodeFormula x)[j] then 1 else 2) (m := .stay) rfl rfl
    (by cases h : (encodeFormula x)[j] <;>
      simp [bit,data,SATMarks.unchanged,Machine.initialTape_get _ j lt,h])
  rw [Motion.offset,Int.add_zero] at v
  exact ⟨_,v,by cases (encodeFormula x)[j] <;> rfl⟩

theorem clear (i k j : Nat) (hi : i ≤ B) (hk : k ≤ B) (hj : j ≤ B) :
    ∃ t ≤ 4*B+16, Call cleanup j (T (state (some k) i k)) t true i (input x a b k) := by
  have p := SATClear.remove x (state (some k) i k) .left j k hj rfl
  rw [show update (state (some k) i k) .left none = origin (some k) i by
    funext l; cases l <;> rfl] at p
  have q := SATClear.remove x (origin (some k) i) .firstEnd k i hk rfl
  rw [show update (origin (some k) i) .firstEnd none = target (some k) by
    funext l; cases l <;> rfl] at q
  exact ⟨_,by omega,lift_call x a b (pass p q)⟩

theorem query_call {n : Nat} (op : Machine n alphabet) (i k : Nat) (lt : i+3+k < B)
    (y : Bool) (probe : ∀ p : Pins, Call (liftPins op) (i+3+k : Nat) (T p) 1 y
      (i+3+k : Nat) (T p)) :
    Runs (query op) i (input x a b k) y (clock B) := by
  obtain ⟨_,ht,p⟩ := begin_call x a b (some k) i (by omega)
  let s := T (state (some k) i 0)
  have hop (l : Int) : Call SATRankReturn.hop l s 1 true (l+1) s :=
    ⟨1,InputCursor.unchanged (m := .right) rfl rfl rfl,rfl⟩
  have go : Call SATRankReturn.jump i s 3 true (i+3 : Nat) s := by
    rw [show (↑(i+3 : Nat) : Int) = i+1+1+1 by omega]
    exact pass (hop i) (pass (hop _) (hop _))
  obtain ⟨_,hu,q⟩ := SATRegisterOffset.offset x a b k i k 0 (i+3) (by omega) (by omega) (by omega)
  obtain ⟨_,hv,r⟩ := clear x a b i k (i+3+k) (by omega) (by omega) (by omega)
  have := Nat.le_trans hu (Nat.mul_le_mul_right _ (by omega : k+1 ≤ B+1))
  exact ⟨_,by unfold clock; omega,pass p (pass go (pass q
    (BooleanLink.call (fun y _ => y) (probe _) r)))⟩

theorem call (i k : Nat) (lt : i+3+k < B) :
    Runs machine i (input x a b k) (encodeFormula x)[i+3+k] (clock B) :=
  query_call x a b bit i k lt _ (fun p => read x a b p _ lt)

end ATL.Complexity.SATRegisterBit
