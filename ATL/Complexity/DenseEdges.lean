import ATL.Complexity.DenseArena

/-! Emit edges from the row and its projected rank. The proof compares
lists occurrence for occurrence, without sorting or discarding duplicates. -/
namespace ATL.Complexity.DenseEdges
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open DenseArena ProposalBlocks
abbrev Edge := Id S a × Id S a

def proposal (r : S.TableRow) : Id S a :=
  Fin.natAdd q (pack (ProposalMove.width S a) r.1
    (ProposalRank.rank (ProposalMove.menus S r.1) a r.2))

def rows : List S.TableRow :=
  (List.finRange q).flatMap fun s => (S.jointProfiles s).map fun j => ⟨s,j⟩

def edges : List (Edge S a) :=
  (rows S).map (fun r => (Fin.castAdd _ r.1,proposal S a r)) ++
  (rows S).map (fun r => (proposal S a r,Fin.castAdd _ (S.transition r.1 r.2)))

theorem proposal_eq (r : S.TableRow) :
    proposal S a r = number S a (.pending r.1 (fun i _ => r.2 i)) :=
  Fin.ext (pending S a r.1 r.2).symm

theorem exact :
    edges S a = (S.arenaEdgeList C).map (fun e => (number S a e.1,number S a e.2)) := by
  rw [edges,FiniteCGS.arenaEdgeList,List.map_append,List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro r _
    rw [proposal_eq]; rfl
  · apply List.map_congr_left
    intro r _
    rw [proposal_eq]; rfl

theorem length : (edges S a).length = 2*S.transitionCount := by
  rw [exact,List.length_map,FiniteCGS.arenaEdgeList_length]

theorem adjacent (i j : Id S a) :
    (i,j) ∈ edges S a ↔ (arena G C).Edge (vertex S a i) (vertex S a j) := by
  rw [exact,← FiniteCGS.mem_arenaEdgeList]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,e,eq⟩ := List.mem_map.mp h
    have ueq : number S a u = i := congrArg Prod.fst eq
    have veq : number S a v = j := congrArg Prod.snd eq
    subst i; subst j
    simpa only [decode] using e
  · intro h
    exact List.mem_map.mpr ⟨_,h,by simp [encode]⟩

variable [DecidableEq (Vertex S a)]

def rename (i : S.ArenaId C) := number S a (S.arenaNode C i)
def back (i : Id S a) := S.arenaId C (vertex S a i)

theorem forward (i : S.ArenaId C) : back S a (rename S a i) = i := by
  rw [back,rename,decode,FiniteCGS.id_node]

theorem reverse (i : Id S a) : rename S a (back S a i) = i := by
  rw [rename,back,FiniteCGS.node_id,encode]

theorem relabel :
    edges S a = (S.numberedEdges C).map (fun e => (rename S a e.1,rename S a e.2)) := by
  rw [exact,FiniteCGS.numberedEdges,List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  simp [rename]

end ATL.Complexity.DenseEdges
