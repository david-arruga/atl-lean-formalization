import ATL.Complexity.ProposalBlocks

/-! The projected digits at a state are precisely the legal
coalition moves, including the empty move. -/
namespace ATL.Complexity.ProposalMove
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open ProposalRank ProfileInverse

def menus (s : Fin q) : Menus k := fun i => ⟨S.moveCount s i,S.moves_pos s i⟩
def width (s : Fin q) := count (menus S s) a
variable (s : Fin q)

def extend (m : Game.CoalitionMove G C s) : Joint (menus S s) :=
  fun i => if h : a i = true then m i h else ⟨0,S.moves_pos s i⟩

def number (m : Game.CoalitionMove G C s) : Fin (width S a s) :=
  rank (menus S s) a (extend S a s m)

def complete (j : Fin (width S a s)) : Joint (menus S s) :=
  ProposalFiber.merge (menus S s) a (unrank _ j)
    (fun i => ⟨0,((radix (menus S s) (fun u => !a u)) i).property⟩)

def move (j : Fin (width S a s)) : Game.CoalitionMove G C s :=
  fun i _ => complete S a s j i

theorem row (j : Joint (menus S s)) :
    number S a s (fun i _ => j i) = rank (menus S s) a j := by
  apply (agree _ _ _ _).mpr
  intro i h
  simp [extend,h]

theorem encode (j : Fin (width S a s)) : number S a s (move S a s j) = j := by
  unfold move
  rw [row]
  unfold rank complete
  rw [ProposalFiber.left]
  exact inverse _ j

theorem decode (m : Game.CoalitionMove G C s) : move S a s (number S a s m) = m := by
  have e := encode S a s (number S a s m)
  have f := (agree (menus S s) a _ _).mp e
  funext i h
  have g := f i h
  have hi : a i = true := h
  have ext (v : Game.CoalitionMove G C s) : extend S a s v i = v i h := by
    exact dif_pos hi
  exact (ext _).symm.trans (g.trans (ext _))

theorem exact (j : Joint (menus S s)) (m : Game.CoalitionMove G C s) :
    rank (menus S s) a j = number S a s m ↔ Game.Compatible G C s m j := by
  rw [← row]
  constructor
  · intro h
    have e := congrArg (move S a s) h
    have e := (decode S a s (fun i _ => j i)).symm.trans (e.trans (decode S a s m))
    subst m
    exact fun _ _ => rfl
  · intro h
    apply congrArg (number S a s)
    funext i hi
    exact h i hi

end ATL.Complexity.ProposalMove
