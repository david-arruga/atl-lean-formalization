import ATL.Complexity.AtomCopies
import ATL.Complexity.Decrement
import ATL.Complexity.IndexOrder

/-! The field is physically big endian. Lists in the register proof
start at the low end. A modified cell retains its original bit. -/
namespace ATL.Complexity.AtomRegister
open Encoding RegionTape DecisionLink

def fence : Symbol 21 := .work 5
def pin (b : Bool) : Symbol 21 := if b then .work 7 else .work 6
def digit (o b : Bool) : Symbol 21 :=
  if o = b then .input b else if o then .work 13 else .work 12

def field (s : Tape 21) (k : Int) : Word → Word → Tape 21
  | o :: os, b :: bs => write (field s k os bs) (k+os.length+1) (digit o b)
  | _, _ => s

theorem outside (s : Tape 21) (k : Int) (os bs : Word) (i : Int)
    (h : i ≤ k ∨ k+os.length < i) : field s k os bs i = s i := by
  induction os generalizing bs with
  | nil => rfl
  | cons o os ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.length_cons] at h
      rw [field,RegionTape.write,if_neg (by omega),ih _ (by omega)]

theorem commute (s : Tape 21) (k : Int) (os bs : Word) (i : Int) (x : Symbol 21)
    (h : i ≤ k ∨ k+os.length < i) :
    write (field s k os bs) i x = field (write s i x) k os bs := by
  induction os generalizing bs with
  | nil => rfl
  | cons o os ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.length_cons] at h
      simp only [field]
      rw [← ih _ (by omega)]
      funext j
      simp only [RegionTape.write]
      split <;> split <;> first | rfl | omega

theorem inside (s : Tape 21) (k : Int) (os bs : Word) (eq : os.length = bs.length)
    (i : Int) (l : k < i) (u : i ≤ k+os.length) :
    ∃ o b, field s k os bs i = digit o b := by
  induction os generalizing bs with
  | nil => simp at u; omega
  | cons o os ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      rw [List.length_cons] at u
      rw [field,RegionTape.write]
      split
      · exact ⟨_,_,rfl⟩
      · exact ih _ (by simpa using eq) (by omega)

theorem identity (s : Tape 21) (k : Int) (os : Word)
    (h : ∀ i : Nat, i < os.length → s (k+os.length-i) = .input os[i]!) :
    field s k os os = s := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have e := h 0 (by simp)
    simp at e
    rw [field,ih (by
      intro i l
      have a := h (i+1) (by simpa using l)
      rw [List.length_cons,show k+((os.length+1 : Nat) : Int)-((i+1 : Nat) : Int) =
        k+os.length-i by omega] at a
      exact a)]
    funext j
    rw [RegionTape.write]
    split
    · subst j; simp [digit,Int.add_assoc,e]
    · rfl

theorem lowValue (w : Word) : BinaryCounter.value w.reverse = IndexOrder.value w := by
  induction w using IndexOrder.snoc_induction with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.reverse_append,IndexOrder.snoc]
    change b.toNat + 2 * BinaryCounter.value w.reverse = _
    rw [ih,Nat.add_comm]

end ATL.Complexity.AtomRegister
