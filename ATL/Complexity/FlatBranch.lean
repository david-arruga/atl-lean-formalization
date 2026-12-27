import ATL.Complexity.FlatFullForward

/-! A finite root table with a deterministic tail for each profile. The last row is absorbing. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

abbrev Node (n : Nat) (w : Word) (N : Nat) := Option (Profile n w × Fin N)

variable {w : Word}

def position (d : 2 ≤ N) (i : Nat) : Fin N := ⟨clip N i,by unfold clip; omega⟩

def route (d : 2 ≤ N) (j : Profile n w) : Nat → Node n w N
  | 0 => none
  | t+1 => some (j,position d (t+1))

def advance (d : 2 ≤ N) : Node n w N → Profile n w → Node n w N
  | none, j => some (j,position d 1)
  | some (j,i), _ => some (j,position d (i.val+1))

def chain (d : 2 ≤ N) (n : Nat) (f : Tree k p) (x : Word)
    (Z : Profile n (tree f) → Word) : Model (Fin n) (Node n (tree f) N) (Fin p) where
  Action _ _ := Fin (base (tree f)+base (tree f))
  actionNonempty _ _ := ⟨⟨0,by unfold base; omega⟩⟩
  next := advance d
  label s a := ATSCell.bit (s.elim x (fun ji => row N (Z ji.1) ji.2.val)) a.val = true

variable (d : 2 ≤ N) {f : Tree k p} {x : Word} {Z : Profile n (tree f) → Word}

theorem follows {v : Nat → Node n (tree f) N} (h : legal (chain d n f x Z) none v)
    (j : Profile n (tree f)) (e : v 1 = route d j 1) : v = route d j := by
  funext i
  cases i with
  | zero => exact h.1
  | succ i =>
    induction i with
    | zero => exact e
    | succ i ih =>
      obtain ⟨a,g⟩ := h.2 (i+1)
      change advance d (v (i+1)) a = v (i+1+1) at g
      rw [← g,ih]
      change some (j,position d ((position d (i+1)).val+1)) = some (j,position d (i+1+1))
      have t : position d ((position d (i+1)).val+1) = position d (i+1+1) := by
        apply Fin.ext; simp only [position,clip]; omega
      rw [t]

end ATL.Complexity.FlatSAT.Temporal
