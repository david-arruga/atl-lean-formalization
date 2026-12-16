import ATL.Complexity.SparseOffsets

/-! Exact ordered edge refinement for the numeric stream. Projected
ranks are zipped with the original successor array, including repeats. -/
namespace ATL.Complexity.SparseEdges
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open SparseArena SparseOffsets ProposalMove ProposalBlocks

def records (l : List (Fin q)) : List S.TableRow :=
  l.flatMap fun s => (S.jointProfiles s).map fun j => ⟨s,j⟩

def dest (r : S.TableRow) := (DenseEdges.proposal S a r).val

theorem address (s : Fin q) (j : Joint (menus S s)) :
    dest S a ⟨s,j⟩ = q+offset (width S a) s + (ProposalRank.rank (menus S s) a j).val := by
  rw [Nat.add_assoc]; rfl

theorem stream (s : Fin q) :
    (ProposalStream.run a (prepare S s).active).rows =
      (S.jointProfiles s).map (fun j : (i : Fin k) → Fin (S.moveCount s i) => (ProposalRank.rank (menus S s) a j).val) :=
  ProposalStream.order (menus S s) a

theorem pair (l : List (Fin q)) (b : Nat)
    (h : aligned (width S a) (fun s => q+offset (width S a) s) l b) :
    let z := build a (l.map (prepare S)) b
    z.first = (records S l).map (fun r => (r.1.val,dest S a r)) ∧
    z.second = (records S l).map (fun r => (dest S a r,(S.transition r.1 r.2).val)) := by
  induction l generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons s l ih =>
    rw [aligned] at h
    obtain ⟨eq,next⟩ := h
    have e : ProposalStream.width (ProposalStream.mask a) (prepare S s).active = width S a s :=
      ProposalStream.proposals _ _
    have t : (prepare S s).targets = (S.jointProfiles s).map (fun j => (S.transition s j).val) := rfl
    have g : (prepare S s).state = s.val := rfl
    obtain ⟨u,v⟩ := ih _ next
    have addr (j : (i : Fin k) → Fin (S.moveCount s i)) : dest S a ⟨s,j⟩ =
        b + (ProposalRank.rank (menus S s) a j).val := by rw [← eq]; exact address S a s j
    have z := paired (fun j : (i : Fin k) → Fin (S.moveCount s i) => (ProposalRank.rank (menus S s) a j).val)
      (fun j => (S.transition s j).val) b (S.jointProfiles s)
    simp only [List.map_cons,build,e,stream,t,g,u,v]
    rw [z]
    simp only [records,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,addr,
      and_self]

def forget (e : DenseEdges.Edge S a) := (e.1.val,e.2.val)

theorem exact :
    (run a S).first ++ (run a S).second = (DenseEdges.edges S a).map (forget S a) := by
  obtain ⟨u,v⟩ := pair S a _ _ (blocks (width S a) q)
  rw [run,u,v,DenseEdges.edges,List.map_append,List.map_map,List.map_map]
  rfl

theorem length :
    (run a S).first.length + (run a S).second.length = 2*S.transitionCount := by
  rw [← List.length_append,exact,List.length_map,DenseEdges.length]

theorem inRange (e : Edge) (h : e ∈ (run a S).first ++ (run a S).second) :
    e.1 < (run a S).limit ∧ e.2 < (run a S).limit := by
  rw [exact] at h
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
  rw [(bounds a S).2.2]
  exact ⟨u.isLt,v.isLt⟩

end ATL.Complexity.SparseEdges
