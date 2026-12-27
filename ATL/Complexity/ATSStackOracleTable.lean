import ATL.Complexity.ATSStackOracle
import ATL.Complexity.ATSStackCompiler

/-! The physical table. One dispatch instruction precedes each sweep.
Ordinary dispatch commits to a stack edit and optionally appends a bit.
Oracle dispatch commits to identity edits in the selected control.
The remaining sweep executes exactly the deterministic column rules. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing
abbrev Phase (Q K A : Type) := PC Q K A ⊕ (Q × Edits K A)

variable {Q K A : Type} [Listing Q] [Listing K] [Listing A]
  (P : Table Q K A)

noncomputable section

abbrev count (Q K A : Type) [Listing Q] [Listing K] [Listing A] := size (Phase Q K A)
abbrev Cmd (Q K A : Type) [Listing Q] [Listing K] [Listing A] :=
  ATSOracleTape.Command (count Q K A) (size (Column K A))

def ready (q : Q) : Phase Q K A := .inl (.ready q)
def armed (q : Q) (es : Edits K A) : Phase Q K A := .inr (q,es)

def plain : Program Q K A :=
  ⟨P.start,P.answer,fun q _ => (q,fun _ => .stay),P.input⟩

def embed (c : Step Q K A) : Cmd Q K A :=
  .ordinary ⟨code (Sum.inl (read c.target) : Phase Q K A),c.write,c.move⟩ none

def dispatch (x : Letter K A) : OpCode Q K A → Cmd Q K A
  | .ordinary q es bit => .ordinary ⟨code (armed q es),x,.stay⟩ bit
  | .ask l r => .ask (code (armed (K := K) (A := A) l (fun _ => .stay)))
      (code (armed (K := K) (A := A) r (fun _ => .stay)))

def micro (u : Phase Q K A) (x : Letter K A) : Cmd Q K A :=
  match u with
  | .inl (.ready q) => dispatch x (P.instruction q ((plain P).unpack x))
  | .inl p => embed ((plain P).micro p x)
  | .inr (q,es) => embed (go (.scan q es none ((plain P).unpack x)) .blank .right)

def answer : Phase Q K A → Option Bool
  | .inl (.ready q) => P.answer q
  | _ => none

def compile : ATSOracleTape.Table (count Q K A) (size (Column K A)) where
  start := code (ready (K := K) (A := A) P.start)
  answer x := answer P (read x)
  instruction x := micro P (read x)

end

end ATL.Complexity.ATSStack.Oracle
