import ATL.Complexity.WidthLoop
import ATL.Complexity.GameHeaders

/-! Enter the width loop directly from the three checked headers. -/
namespace ATL.Complexity.WidthEntry
open Encoding Block TapeView TapeSweep TickPath WidthControl WidthPass WidthReturn WidthLoop
open GameHeaders

def beginAt (l : Strip) (n : Nat) (w : Word) :=
  view (0 : Label) (zero :: bank l (plain n)) (suffixCells w)

theorem enter (l : Strip) (n : Nat) (w : Word) :
    Path WidthControl.machine (beginAt l n w) (n+4) (phaseStart l (plain n) [] w) := by
  obtain ⟨x,r,e⟩ : ∃ x r, suffixCells w = x :: r := by
    cases w <;> exact ⟨_,_,rfl⟩
  have a : Path WidthControl.machine (beginAt l n w) 1
      (view 1 (bank l (plain n)) (zero :: suffixCells w)) := by
    rw [beginAt,e]
    exact TapeView.left _ _ rfl rfl
  have b := back (l := bank l (plain n)) (suffixCells w) (by simp [bank])
    (M := WidthControl.machine) (p := 1) (q := 2) (x := zero) (y := zero) rfl rfl
  have path := join (join a b) (again ..)
  rw [show (plain n).length = n by simp [plain],show 1+1+(n+2) = n+4 by omega] at path
  exact path

theorem plain_mass (n : Nat) : mass (plain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show plain (n+1) = true :: plain n from List.replicate_succ,mass,ih]
    simp [Nat.add_comm]

theorem width (q : Positive) : rounds (plain (q.val-1)) = indexWidth q.val := by
  rw [rounds,plain_mass,indexWidth]

theorem header (d : Nat) : putHeader d [] = plain d ++ [false] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [putHeader,ih,show plain (d+1) = true :: plain d from List.replicate_succ]
    rfl

def prior (k p : Positive) : Strip := (raw 3 (positive.bits k ++ plain p.val)).reverse

theorem left_cells (k p q : Positive) :
    (zero :: bank (prior k p) (plain (q.val-1))).reverse = raw 3 (bits k p q []) := by
  rcases q with ⟨_|n,h⟩
  · contradiction
  · change (zero :: bank (prior k p) (plain n)).reverse =
      raw 3 (positive.bits k ++ (positive.bits p ++ (putHeader (n+1) [] ++ [])))
    rw [show positive.bits p = plain p.val ++ [false] from header _,header (n+1),
      show plain (n+1) = true :: plain n from List.replicate_succ]
    simp [bank,prior,raw,plain,liveBit,zero,one]

theorem finish_view (k p q : Positive) (u w : Word) {m : Nat} (label : Fin m) :
    view label (raw 3 u.reverse ++ zero :: bank (prior k p) (plain (q.val-1))) (suffixCells w) =
    ⟨label,(consumed k p q : Int)+u.length,Machine.initialTape (bits k p q (u ++ w))⟩ := by
  let l := zero :: bank (prior k p) (plain (q.val-1))
  have len : l.length = consumed k p q := by
    have e := congrArg List.length (left_cells k p q)
    rw [List.length_reverse,raw,List.length_map,GameHeaders.length,List.length_nil,Nat.add_zero] at e
    exact e
  have eq : bits k p q (u ++ w) = bits k p q [] ++ (u ++ w) := by simp [GameHeaders.bits]
  change view label (raw 3 u.reverse ++ l) _ = _
  rw [view,List.length_append,len,List.reverse_append,show l.reverse = _ from left_cells k p q,
    eq,← pad]
  simp [raw,suffixCells,Int.add_comm]

theorem initial_view (k p q : Positive) (w : Word) :
    beginAt (prior k p) (q.val-1) w =
      ⟨WidthControl.machine.start,consumed k p q,Machine.initialTape (bits k p q w)⟩ := by
  simpa only [show WidthControl.machine.start = 0 from rfl,beginAt,raw,List.reverse_nil,List.map_nil,List.length_nil,Int.natCast_zero,Int.add_zero,List.nil_append] using
    finish_view k p q [] w WidthControl.machine.start

end ATL.Complexity.WidthEntry
