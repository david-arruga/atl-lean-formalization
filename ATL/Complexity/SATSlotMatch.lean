import ATL.Complexity.SATSlotSweep

/-! A match visitor for two locally consistent masks. Only the vote
guard computations remain parameters of the visitor. -/
namespace ATL.Complexity.SATSlotMatch
open Encoding SATCanvas SATSite SATLocalRead SATSlotLogic SATSlotRule SATSlotNode
open SATChildView SATQuerySweep SATChoices SATTableCounter TypeElimination Voting

def machine (A : Programs) :=
  combine (· && ·) (SATSlotSweep.machine A false) (SATSlotSweep.machine A true)

def budget (b c : Nat) := 2*SATSlotSweep.budget b c

theorem bound (b c : Nat) : budget b c ≤ 16800*(b+5)^7+4*b*c := by
  have cap := SATLocalFilter.bound b
  have h : SATSlotSweep.cost b c ≤ SATLocalSweep.cost b + 2*c := by
    unfold SATSlotSweep.cost SATSlotNode.price SATLocalSweep.cost
    have hp : 1 ≤ SATLocalRead.price b := by unfold SATLocalRead.price; omega
    omega
  have t := Nat.mul_le_mul_left b h
  rw [Nat.mul_add,Nat.mul_left_comm b 2] at t
  unfold SATLocalSweep.budget at cap
  unfold budget SATSlotSweep.budget
  rw [Nat.mul_assoc 4]
  omega

variable (x : FormulaInput) (p w : Word) (a b : Ink) (A : Programs) (G : Guards) (C : Nat)
local notation "B" => List.length (encodeFormula x)

theorem call (pos : 0 < x.players) (hp : p.length = dim x) (hw : w.length = dim x)
    (tp : IsType x.tree (· ∈ pick (closure x.tree) p))
    (tw : IsType x.tree (· ∈ pick (closure x.tree) w)) (v : RootProfile x.tree)
    (ok : Correct x G v)
    (impl : Implements x (SATMembership.ink x p a) (SATMembership.ink x w b) A G C) :
    Runs (machine A) (-3) (pairTape (frame x p a) (frame x w b))
      (decide (Matches x.tree (pick (closure x.tree) p) (pick (closure x.tree) w) v))
      (budget B C) := by
  have h := SATSlotSweep.call x (SATMembership.ink x p a) (SATMembership.ink x w b) A G C
  have path := (h false pos impl).combine (· && ·) (h true pos impl)
  rw [home,home,SATQueryTape.clean,SATQueryTape.clean,SATMembership.selected a p hp,
    SATMembership.selected b w hw,agreement x G v _ _ tp tw ok] at path
  rw [budget,Nat.two_mul]
  exact path

end ATL.Complexity.SATSlotMatch
