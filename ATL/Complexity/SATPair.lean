import ATL.Complexity.SATSeek

/-! Compare the two current cells. An exclusive end is a distinct
observation, even when its cell also contains another constructor. -/
namespace ATL.Complexity.SATPair
open Encoding SATPins SATSeek DecisionLink DecisionSeq

def pair (i j a b : Nat) : Pins
  | .left => some i
  | .right => some j
  | .firstEnd => some a
  | .secondEnd => some b

def probe (f : SATPins.Cell → Bool) : Machine 3 alphabet where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if f z then 1 else 2,z,.stay⟩

theorem test (f : SATPins.Cell → Bool) (s : Store) (i : Int) :
    Call (probe f) i s 1 (f (s i)) i s := by
  have path := InputCursor.unchanged (M := probe f) (s := s) (i := i) (p := 0)
    (q := if f (s i) then 1 else 2) (m := .stay) rfl rfl rfl
  rw [Motion.offset,Int.add_zero] at path
  refine ⟨_,path,?_⟩
  cases h : f (s i) <;> rfl

def bit (z : SATPins.Cell) := value z == .input true
def observe (e v : Bool) : Option Bool := if e then none else some v
def check (e v : Bool) (z : SATPins.Cell) :=
  observe e v == observe (has .secondEnd z) (bit z)

abbrev matchBit (e : Bool) := PaintLink.choose
  (fun v => follow (seek .right) (probe (check e v))) (probe bit)

abbrev checker := PaintLink.choose matchBit (probe (has .firstEnd))

def sample (w : Word) (i a : Nat) := observe (a == i) (w[i]? == some true)

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "w" => encodeFormula x

theorem cell (p : Pins) (i : Nat) : bit (store p s i) = (w[i]? == some true) := by
  rw [bit,data,SATMarks.unchanged]
  simp only [Machine.initialTape,if_neg (show ¬ (i : Int) < 0 by omega),Int.toNat_natCast]
  cases w[i]? with
  | none => rfl
  | some v => cases v <;> rfl

theorem compare (i j a b : Nat) (hi : i ≤ (w).length) :
    let v := store (pair i j a b) s
    Call checker i v (1+(1+((i+6+j+1)+1))) (sample w i a == sample w j b) j v := by
  let p := pair i j a b
  let v := store p s
  let e := has .firstEnd (v i)
  let d := bit (v i)
  have f := find x p .right i j hi rfl
  have path := pass f (test (check e d) v j)
  have read := PaintLink.call (fun v => follow (seek .right) (probe (check e v)))
    (test bit v i) path
  have both := PaintLink.call matchBit (test (has .firstEnd) v i) read
  have eq : check e d (v j) = (sample w i a == sample w j b) := by
    simp only [check,e,d,v,flag,cell,sample,p,pair]
    simp
  rw [eq] at both
  exact both

abbrev move (k : Key) := follow (write k false .right) (write k true .stay)

theorem shift (p : Pins) (k : Key) (i : Nat) (h : p k = some i) :
    Call (move k) i (store p s) 2 true (i+1 : Nat)
      (store (update p k (some (i+1))) s) := by
  have u := SATPins.change p s i k false .right (.inr h)
  have v := SATPins.change (update p k none) s (i+1) k true .stay
    (.inl (by simp [update]))
  have eq : update (update p k none) k (some (i+1)) = update p k (some (i+1)) := by
    funext l
    by_cases h : l = k <;> simp [update,h]
  simp only [if_true,Motion.offset,Int.add_zero,eq] at v
  exact pass u v

abbrev more := probe (fun z => !has .secondEnd z)
abbrev advance := follow more (follow (move .right) (follow (seek .left) (move .left)))

theorem finish (i j a : Nat) :
    let v := store (pair i j a j) s
    Call advance j v 1 false j v := by
  have r := test (fun z => !has .secondEnd z) (store (pair i j a j) s) j
  simp [flag,pair] at r
  exact fail _ r

theorem step (i j a b : Nat) (hj : j < b) (hb : b ≤ (w).length) :
    Call advance j (store (pair i j a b) s) (1+(2+((j+1+6+i+1)+2))) true
      (i+1 : Nat) (store (pair (i+1) (j+1) a b) s) := by
  have r := test (fun z => !has .secondEnd z) (store (pair i j a b) s) j
  simp [flag,pair,show (b == j) = false by simp; omega] at r
  have u := shift x (pair i j a b) .right j rfl
  have v := shift x (pair i (j+1) a b) .left i rfl
  rw [show update (pair i j a b) .right (some (j+1)) = pair i (j+1) a b by
    funext k; cases k <;> rfl] at u
  rw [show update (pair i (j+1) a b) .left (some (i+1)) = pair (i+1) (j+1) a b by
    funext k; cases k <;> rfl] at v
  exact pass r (pass u (pass (find x _ .left (j+1) i (by omega) rfl) v))

end ATL.Complexity.SATPair
