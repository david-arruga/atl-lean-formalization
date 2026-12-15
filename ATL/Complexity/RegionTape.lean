import ATL.Complexity.MarkedLoop
import ATL.Encoding.RegionStack

/-! Materialize only the truth bits, with a separator after each vector.
The leftmost vector is the top. The blank at −3 is never a stack cell. -/
namespace ATL.Complexity.RegionTape
open Encoding RegionPass ProgramIndex DecisionLink

abbrev Cell := Symbol 21
abbrev Strip := List Cell
def sep : Cell := .work 2

def write (s : Tape 21) (i : Int) (x : Cell) : Tape 21 := fun k => if k = i then x else s k

def place (s : Tape 21) (i : Int) : Strip → Tape 21
  | [] => s
  | x :: xs => write (place s (i+1) xs) i x

theorem outside (s : Tape 21) (i : Int) (xs : Strip) (k : Int)
    (h : k < i ∨ i+xs.length ≤ k) : place s i xs k = s k := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [place,write,if_neg (by omega),ih _ (by omega)]

theorem append (s : Tape 21) (i : Int) (xs ys : Strip) :
    place s i (xs ++ ys) = place (place s (i+xs.length) ys) i xs := by
  induction xs generalizing i with
  | nil => simp [place]
  | cons x xs ih =>
    rw [List.cons_append,place,ih,List.length_cons,place,
      show i+1+xs.length = i+((xs.length+1 : Nat) : Int) by omega]

variable {q : Nat}
def cells : List (Report q) → Strip
  | [] => []
  | r :: rs => TapeView.raw 21 r.bits.toList ++ sep :: cells rs

theorem length (rs : List (Report q)) : (cells rs).length = rs.length * (q+1) := by
  induction rs with
  | nil => simp [cells]
  | cons r rs ih => simp [cells,TapeView.raw,ih,Nat.succ_mul]; omega

def origin (xs : Strip) : Int := -3 - xs.length
def store (s : Tape 21) (xs : Strip) := place s (origin xs) xs

theorem keep (s : Tape 21) (xs : Strip) (k : Int) (h : -3 ≤ k) :
    store s xs k = s k := outside _ _ _ _ (.inr (by unfold origin; omega))

theorem push (s : Tape 21) (xs ys : Strip) :
    store s (xs ++ ys) = place (store s ys) (origin (xs ++ ys)) xs := by
  unfold store
  rw [append,show origin (xs ++ ys)+xs.length = origin ys by
    unfold origin; rw [List.length_append]; omega]

variable (x : GameInput)
def layout (rs : List (Report x.states.val)) := store (result x) (cells rs)

theorem vacant (i : Int) (h : i < -3) : result x i = .blank := by
  unfold result IndexPass.output BitTrack.tape
  rw [Machine.initialTape_blank _ _ (.inl (by omega))]
  have e : OpPositions.marks BitTrack.clear
      (OpPositions.starts (2+(data x).length) (Instructions.code x.formula)) (i+2) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,OpPositions.marked]
    simp only [BitTrack.clear,Bool.false_eq_true,false_or]
    rintro ⟨j,_,e⟩
    omega
  rw [e]; rfl

theorem footprint (rs : List (Report x.states.val)) (cap : rs.length ≤ x.formula.decode.nodeCount) :
    (cells rs).length ≤ (encodeGame x).length * ((encodeGame x).length+1) := by
  have fit := GameBounds.decoded (x := x) (w := encodeGame x) (by simp)
  have := fit.nodes
  rw [length]
  exact Nat.mul_le_mul (by omega) (Nat.succ_le_succ fit.states)

end ATL.Complexity.RegionTape
