import ATL.Encoding.ListedRadixFold
import ATL.Encoding.ListedRadixBorrow

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

open Arithmetic

def replay (us : List Path.Spine) (actions : List Nat) (acc : List Path.Spine × Nat) :=
  actions.foldl (fun t a => Path.prepend a us t) acc

theorem replay_eq (us : List Path.Spine) (n : Nat) (acc : List Path.Spine × Nat) :
    replay us (List.range n).reverse acc = (down us n acc).1 := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,down]
    exact ih _

theorem binary_expand (us : List Path.Spine) (n : Nat) :
    let t := drain n (Header.build n).digits
    replay us (t.1.map number) ([],0) = Path.expand us (List.finRange n) ∧
      t.2 = visits n := by
  simp only [descending,replay_eq,down_expand,down_visits]
  trivial

def writeOnes (xs : List Word) (w : Word) :=
  xs.foldr (fun _ r => true :: r) (false :: w)

theorem write_eq (xs : List Word) (w : Word) : writeOnes xs w = putHeader xs.length w := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold writeOnes at *
    rw [List.foldr_cons,ih,List.length_cons,putHeader]

theorem binary_header (n : Nat) (w : Word) :
    let t := drain n (Header.build n).digits
    writeOnes t.1 w = (header n w).1 ∧ t.2 = visits n := by
  have e := congrArg List.length (descending n)
  simp only [List.length_map,List.length_reverse,List.length_range] at e
  simp [write_eq,e,header_eq,down_visits]

theorem measure_register {α : Type} (xs : List α) :
    let t := Header.build xs.length
    number t.digits = (measure xs).1 ∧
    t.visits + 2*(drain xs.length t.digits).2 = 3*visits xs.length := by
  simp only [Header.value_build,measure_eq,down_visits,visits]
  exact ⟨trivial,by omega⟩

theorem width_bound (n B : Nat) (le : n ≤ B) :
    (Header.build n).digits.length ≤ Directory.bits B := by
  apply Header.minimal_build
  rw [Header.value_build]
  exact Nat.lt_of_le_of_lt le (Directory.fits_end B)

end ATL.Encoding.Listed.Wire.Pull.Radix
