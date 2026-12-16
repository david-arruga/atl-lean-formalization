import ATL.Complexity.ProposalStream

/-! Build both edge lists from prepared rows and a mask. Carry the
next free proposal index across rows. The executable input contains
successor numbers, not functions of joint moves. -/
namespace ATL.Complexity.SparseArena
open Encoding ActiveMenus

structure Row where
  state : Nat
  active : List Entry
  targets : List Nat

abbrev Edge := Nat × Nat

structure Output where
  first : List Edge
  second : List Edge
  limit : Nat
  visits : Nat
  digits : Nat

variable {k : Nat} (a : Fin k → Bool)
def build : List Row → Nat → Output
  | [], b => ⟨[],[],b,0,0⟩
  | r :: rs, b =>
    let w := ProposalStream.width (ProposalStream.mask a) r.active
    let tail := build rs (b+w)
    let z := ProposalStream.run a r.active
    ⟨z.rows.map (fun i => (r.state,b+i)) ++ tail.first,
      List.zipWith (fun i t => (b+i,t)) z.rows r.targets ++ tail.second,
      tail.limit,z.visits+tail.visits,r.active.length+tail.digits⟩

variable {q p : Nat} (S : FiniteCGS k q p)
def prepare (s : Fin q) : Row :=
  ⟨s.val,directory (ProposalMove.menus S s) 0,
    (S.jointProfiles s).map fun j => (S.transition s j).val⟩

def run := build a ((List.finRange q).map (prepare S)) q

def weight (s : Fin q) := FiniteCGS.actionProduct (S.moveCount s)

theorem volume_eq (s : Fin q) : volume (prepare S s).active = weight S s := by
  rw [prepare,entries_eq]
  exact (GameBounds.product_eq (ProposalMove.menus S s)).symm

theorem measure (l : List (Fin q)) (b : Nat) :
    let z := build a (l.map (prepare S)) b
    z.visits + l.length ≤ 2*(l.map (weight S)).sum ∧
    z.digits + l.length ≤ (l.map (weight S)).sum ∧
    z.limit = b + (l.map (ProposalMove.width S a)).sum := by
  induction l generalizing b with
  | nil => simp [build]
  | cons s l ih =>
    let x := prepare S s
    have e : ProposalStream.width (ProposalStream.mask a) x.active = ProposalMove.width S a s :=
      ProposalStream.proposals _ _
    have f : (ProposalStream.run a x.active).visits+1 ≤ 2*weight S s := by
      rw [← volume_eq,prepare,entries_eq]; exact ProposalStream.work _ _
    have g : x.active.length+1 ≤ weight S s := by rw [← volume_eq]; exact size _
    have h := ih (b+ProposalMove.width S a s)
    unfold x at e f g
    simp only [List.map_cons,build,e,List.length_cons,List.sum_cons]
    omega

theorem bounds :
    (run a S).visits + q ≤ 2*S.transitionCount ∧
    (run a S).digits + q ≤ S.transitionCount ∧
    (run a S).limit = q + ProposalBlocks.total (ProposalMove.width S a) := by
  have h := measure a S (List.finRange q) q
  rw [ProposalBlocks.sum]
  rw [List.length_finRange] at h
  exact h

end ATL.Complexity.SparseArena
