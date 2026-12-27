import ATL.Complexity.ATSPrintIndexFields
import ATL.Complexity.ATSClauseEmitMenus
import ATL.Complexity.ATSSNSATEmitMenu

/-! Agreement with both reduction writers. The input of these stack
subroutines is the retained address stream. Generating that stream
by testing action membership is a separate obligation. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding Frame

namespace Clauses
open ATSClauses
variable {m n : Nat} (x : Instance m n) (s : State n) (a : Player m) (v : Action n a)

theorem destination (i : ATSClauses.S n) :
    Writes program ports (saved (states n).length) (number i)
      (Emit.dest i).out (14*(states n).length) := by
  rw [Emit.dest_out]
  exact address i

theorem proposal_out :
    Writes proposals ports.up (ports.base (saved (states n).length))
      (proposalInput (Emit.members x a v (encode s,s)).1)
      (Emit.proposal x (encode s,s) a v).out
      (proposalTime (states n).length (Emit.visits (encode s,s))) := by
  have p := proposal (Emit.members x a v (encode s,s)).1
  have l := (Emit.members_bound x (encode s,s) a v).2
  rw [Emit.proposal_out,← Emit.members_out]
  exact p.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

def retained := (actions n a).map fun v => (Emit.members x a v (encode s,s)).1

theorem entry_out :
    Writes menus ports.up.up (ports.up.base (ports.base (saved (states n).length)))
      (menuInput (retained x s a)) (Emit.entry x (encode s,s) a).out
      (menuTime (states n).length (Emit.visits (encode s,s)) (actions n a).length) := by
  have bound : ∀ l ∈ retained x s a, l.length ≤ Emit.visits (encode s,s) := by
    intro l mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact (Emit.members_bound x (encode s,s) a v).2
  have h := menu (retained x s a) _ bound
  rw [Emit.entry_out]
  simp only [retained,Emit.members_out,List.length_map,ATSClauses.menu,List.map_map,
    Function.comp_def] at h ⊢
  exact h

end Clauses

namespace Sequential
open ATSSNSAT
variable {m n p : Nat} (x : Instance m n p) (s : State n p) (a : Player m p) (v : Action n a)

theorem destination (i : Emit.Place n p) :
    Writes program ports (saved (states n p).length) (number i)
      (Emit.address i).out (14*(states n p).length) := by
  rw [Emit.address_out]
  exact address i

theorem proposal_out :
    Writes proposals ports.up (ports.base (saved (states n p).length))
      (proposalInput (Emit.selected x s a v).1)
      (Emit.proposal x s a v).out
      (proposalTime (states n p).length ((8*n+3)*p)) := by
  have l := (Emit.selected_bound x s a v).1
  rw [Emit.proposal_out,← Emit.selected_out]
  exact (proposal _).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

def retained := (actions n a).map fun v => (Emit.selected x s a v).1

theorem entry_out :
    Writes menus ports.up.up (ports.up.base (ports.base (saved (states n p).length)))
      (menuInput (retained x s a)) (Emit.entry x s a).out
      (menuTime (states n p).length ((8*n+3)*p) (actions n a).length) := by
  have bound : ∀ l ∈ retained x s a, l.length ≤ (8*n+3)*p := by
    intro l mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact (Emit.selected_bound x s a v).1
  have h := menu (retained x s a) _ bound
  rw [Emit.entry_out]
  simp only [retained,Emit.selected_out,List.length_map,ATSSNSAT.menu,List.map_map,
    Function.comp_def] at h ⊢
  exact h

end Sequential
end ATL.Complexity.ATSPrintIndex
