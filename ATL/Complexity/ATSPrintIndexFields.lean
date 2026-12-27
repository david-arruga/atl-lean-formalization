import ATL.Complexity.ATSPrintIndexList
import ATL.Complexity.ATSPrintIndexRuns
import ATL.Encoding.ListedFields

/-! Exact list-of-addresses and list-of-lists wire formats. The
cardinality stack and framed inputs are unchanged on return.
Repeated destinations, empty proposals and empty menus are kept. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack Frame

theorem Frame.Writes.mono {C A : Type} [DecidableEq A]
    {P : Program C A Bool} {R : Ports A} {B : Stacks A Bool} {w out : Word} {n m : Nat}
    (h : Writes P R B w out n) (le : n ≤ m) : Writes P R B w out m := by
  intro t
  obtain ⟨q,a,p⟩ := h t
  exact ⟨q,a,p.mono le⟩

/-- Recover a first halt for the specified endpoint, including all
output cells, from any path to that endpoint. -/
theorem Frame.Writes.first {C A : Type} [DecidableEq A]
    {P : Program C A Bool} {R : Ports A} {B : Stacks A Bool} {w out : Word} {n : Nat}
    (h : Writes P R B w out n) (tail : Word) :
    let x := (⟨P.start,R.load B w tail⟩ : State C A Bool)
    ∃ t ≤ n, P.answer (P.runFrom x t).control = some true ∧
      (P.runFrom x t).stacks = R.load B w (out ++ tail) ∧
      ∀ s < t, P.answer (P.runFrom x s).control = none := by
  intro x
  obtain ⟨q,a,t,l,e⟩ := h tail
  change P.runFrom x t = _ at e
  have aux {y z : State C A Bool} {t : Nat} (e : P.runFrom y t = z) :
      ∃ u ≤ t, P.runFrom y u = z ∧ ∀ s < u, P.answer (P.runFrom y s).control = none := by
    induction t generalizing y with
    | zero => exact ⟨0,Nat.le_refl _,e,by simp⟩
    | succ t ih =>
      rw [Program.runFrom_step] at e
      cases b : P.answer y.control with
      | some r =>
        rw [show P.tick y = y by rw [Program.tick,b]] at e
        obtain ⟨v,j,p⟩ := ih e
        exact ⟨v,by omega,p⟩
      | none =>
        obtain ⟨v,j,p,k⟩ := ih e
        refine ⟨v+1,by omega,by rw [Program.runFrom_step,p],?_⟩
        rintro (_|s) hs
        · exact b
        · rw [Program.runFrom_step]
          exact k _ (by omega)
  obtain ⟨u,v,b,k⟩ := aux e
  exact ⟨u,by omega,by rw [b]; exact a,by rw [b],k⟩

def ports : Ports K := ⟨.input,.output,by decide⟩

def saved (N : Nat) : Stacks K Bool
  | .size => unary N
  | _ => []

theorem load_ready (q : Q) (N i : Nat) (tail : Word) :
    (⟨q,ports.load (saved N) (unary i) tail⟩ : S) = ready q N i tail := by
  apply congrArg (State.mk q)
  funext k
  cases k <;> rfl

variable {N : Nat}

def number (i : Fin N) := unary i.val

theorem address (i : Fin N) : Writes program ports (saved N)
    (number i) ((Listed.Field.dest N).bits i) (14*N) := by
  intro tail
  refine ⟨.done true,rfl,?_⟩
  change program.Path ⟨.start,ports.load (saved N) (unary i.val) tail⟩ _
    ⟨.done true,ports.load (saved N) (unary i.val) (putIndex i [] ++ tail)⟩
  rw [load_ready,load_ready,← putIndex_append,List.nil_append]
  exact path i tail

def proposals := wrap program ports
def menus := wrap proposals ports.up

def proposalInput (a : List (Fin N)) := stream number a
def menuInput (xs : List (List (Fin N))) := stream proposalInput xs

def proposalTime (N k : Nat) := k*(19*N+6)+3
def menuTime (N k d : Nat) := d*(5*(k*(2*N+1))+proposalTime N k+6)+3

theorem number_length (i : Fin N) : (number i).length ≤ N := by
  rw [number,unary,List.length_replicate]
  exact Nat.le_of_lt i.isLt

theorem proposal (a : List (Fin N)) :
    Writes proposals ports.up (ports.base (saved N)) (proposalInput a)
      ((Listed.Field.dest N).list.bits a) (proposalTime N a.length) := by
  have h := Frame.list program ports (saved N) number (Listed.Field.dest N).bits N
    (14*N) a (fun i _ => number_length i) (fun i _ => address i)
  rw [show 5*N+14*N+6 = 19*N+6 by omega] at h
  exact h

theorem proposal_width (a : List (Fin N)) :
    (proposalInput a).length ≤ a.length*(2*N+1) :=
  stream_bound number N a fun i _ => number_length i

theorem menu (xs : List (List (Fin N))) (k : Nat) (h : ∀ a ∈ xs, a.length ≤ k) :
    Writes menus ports.up.up (ports.up.base (ports.base (saved N))) (menuInput xs)
      ((Listed.Field.dest N).list.list.bits xs) (menuTime N k xs.length) := by
  apply Frame.list proposals ports.up _ proposalInput (Listed.Field.dest N).list.bits
    (k*(2*N+1)) (proposalTime N k) xs
  · intro a ha
    exact Nat.le_trans (proposal_width a) (Nat.mul_le_mul_right _ (h a ha))
  · intro a ha
    exact (proposal a).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h a ha)) _)

theorem menu_width (xs : List (List (Fin N))) (k : Nat) (h : ∀ a ∈ xs, a.length ≤ k) :
    (menuInput xs).length ≤ xs.length * (2*(k*(2*N+1))+1) :=
  stream_bound proposalInput _ xs fun a ha =>
    Nat.le_trans (proposal_width a) (Nat.mul_le_mul_right _ (h a ha))

end ATL.Complexity.ATSPrintIndex
