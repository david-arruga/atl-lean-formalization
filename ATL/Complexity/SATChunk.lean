import ATL.Complexity.SATCandidateTable

/-! Each address stores up to four membership bits in descriptor order.
The all-zero chunk is the physical blank, including at unused cells. -/
namespace ATL.Complexity.SATChunk
open Encoding SATMaskCounter SATMaskTrace SATPins

def add (c : Bool) (w : Word) : Bool × Word :=
  if c then bump w else (false,w)

theorem split (w v : Word) :
    bump (w ++ v) = ((add (bump v).1 w).1,(add (bump v).1 w).2 ++ (bump v).2) := by
  induction w with
  | nil => cases h : bump v with | mk c u => cases c <;> simp [h,add,bump]
  | cons b w ih =>
    rw [List.cons_append,bump,ih]
    cases h : (bump v).1 <;> simp [add,bump]

theorem width (w : Word) : (bump w).2.length = w.length := by
  induction w <;> simp_all [bump]

def pack (w : Word) := SATPins.encode fun k => w[match k with
  | .left => 0 | .right => 1 | .firstEnd => 2 | .secondEnd => 3]?.getD false

def unpack (n : Nat) (z : Symbol 16) : Word :=
  ([Key.left,.right,.firstEnd,.secondEnd].map (decode z)).take n

theorem inverse (w : Word) (h : w.length ≤ 4) : unpack w.length (pack w) = w := by
  simp only [unpack,pack,roundtrip]
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases w with
      | nil => rfl
      | cons c w =>
        cases w with
        | nil => rfl
        | cons d w =>
          cases w with
          | nil => rfl
          | cons => simp at h

theorem clear (n : Nat) : pack (zero n) = .blank := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => cases n <;> rfl

end ATL.Complexity.SATChunk
