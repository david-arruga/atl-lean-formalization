import ATL.Complexity.CounterVisits

/-! Pair counts for the eager strategic algorithm. These are neither
kernel evaluation times nor tick bounds for a composed predecessor. -/
namespace ATL.Complexity.CounterPairs
open Encoding MenuLayout MenuSweep MenuOrdinal CounterVisits CounterSearch

variable {k : Nat} {d : Menus k} {n : Nat}

def pairs (d : Menus k) (n : Nat) :=
  (tour d n).flatMap fun ds => (tour d n).map fun es => (ds,es)

theorem count (enough : entries d ≤ n) : (pairs d n).length = entries d ^ 2 := by
  have l := (CounterVisits.exact enough).2.1
  unfold pairs
  rw [ProfileRank.length_fixed _ _ (entries d) (fun _ => by rw [List.length_map,l]),l,Nat.pow_two]

theorem ordered (enough : entries d ≤ n) :
    (pairs d n).map (fun p => (value p.1,value p.2)) =
      (List.range (entries d)).flatMap fun i => (List.range (entries d)).map fun j => (i,j) := by
  rw [← (CounterVisits.exact enough).1]
  simp [pairs,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem schedule (enough : entries d ≤ n) (c : Fin k → Bool) (target : Nat → Bool) :
    (candidates d c target n).1 =
      (tour d n).foldr (fun ds b =>
        ((tour d n).foldr (fun es a =>
          (!DigitAgreement.check (DigitAgreement.mask c) ds es || target (value es)) && a) true) || b)
        false := by
  have h := (layout d).1
  have a := (reset_spec (fresh d)).2.2.1
  rw [h] at a
  have run (op : Bool → Bool → Bool) (z : Bool) (read : Digits → Nat → Bool) :
      (CounterFold.scan op z read n (fresh d) 0).1 =
        (tour d n).foldr (fun es b => op (read es (value es)) b) z := by
    have t := trace op z read (d := d) (n := n) h (by omega)
    rw [a] at t
    exact t
  simp only [candidates,replies,run]

variable (x : GameInput)
def events (n : Nat) :=
  ((List.finRange x.states.val).map fun s => (pairs (x.rows s).menus n).length).sum

theorem sweep {w : Word} (h : decodeGame w = some x) :
    events x w.length =
      ((List.finRange x.states.val).map fun s => entries (x.rows s).menus ^ 2).sum ∧
    events x w.length ≤ x.game.transitionCount ^ 2 ∧
    x.game.transitionCount ^ 2 ≤ w.length ^ 2 := by
  have fit := (GameBounds.decoded h).transitions
  have eq (s) := count (Nat.le_trans (GameBounds.local_entries x s) fit)
  simp only [events,eq,true_and]
  refine ⟨?_,Nat.pow_le_pow_left fit _⟩
  let m := x.game.transitionCount
  let f := fun s => entries (x.rows s).menus
  have e (l : List (Fin x.states.val)) :
      (l.map fun s => f s ^ 2).sum ≤ (l.map f).sum*m := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (GameBounds.local_entries x s)) ih
  have g := e (List.finRange x.states.val)
  unfold f at g
  rw [← GameBounds.count_eq] at g
  rw [Nat.pow_two]
  exact g

end ATL.Complexity.CounterPairs
