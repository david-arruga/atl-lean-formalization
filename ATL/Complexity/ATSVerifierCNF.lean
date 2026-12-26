import ATL.Complexity.ATSVerifierSeed
import ATL.Complexity.ATSClauseCNF

/-! MC-011. The tableau uses positive claims about concrete
cell values. Each transition propagates one forced value. The
final clauses forbid nonaccepting controls at every position.
This avoids a choice among exponentially many witnesses. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding ATSClauses.CNF

abbrev count (n a H p : Nat) := (p+1) + ClaimGame.claims n a H
abbrev Facts (n a H p : Nat) := Fin (p+1) ⊕ (Fin (H+1) × Index H × Cell n a)
abbrev Assignment (n a H p : Nat) := Fin (count n a H p) → Bool
abbrev Literal (m : Nat) := Fin m × Bool

def codes (n a H p : Nat) : Numbering (Facts n a H p) (count n a H p) :=
  (Numbering.fin (p+1)).sum ((Numbering.fin (H+1)).prod
    ((Numbering.fin (width H)).prod (ClaimGame.cells n a)))

variable {n a H p : Nat} (M : Machine n a)

def witness (n a H : Nat) (i : Fin (p+1)) : Fin (count n a H p) :=
  (codes n a H p).encode (.inl i)

def fact (p : Nat) (t : Fin (H+1)) (i : Index H) (x : Cell n a) : Fin (count n a H p) :=
  (codes n a H p).encode (.inr (t,i,x))

/-- Enumerate one clause per element without repeated search. -/
def block {α : Type} {k m : Nat} (c : Numbering α k)
    (f : α → List (Literal m)) : Form m :=
  (List.finRange k).map fun i => f (c.decode i)

def startClause (p : Nat) (u : Word) (b : Bool) (i : Index H) :
    List (Literal (count n a H p)) :=
  [(witness n a H (slot p u i),!b),(fact p 0 i (seed M p u i b),true)]

def stepClause (p : Nat) (e : Fin H × Index H × ClaimGame.Triple n a) :
    List (Literal (count n a H p)) :=
  let (t,i,l,c,r) := e
  [(fact p t.castSucc (left i) l,false),(fact p t.castSucc i c,false),
    (fact p t.castSucc (right i) r,false),(fact p t.succ i (M.localRule l c r),true)]

def finalClause (p : Nat) (e : Index H × Cell n a) :
    List (Literal (count n a H p)) :=
  let (i,x) := e
  let f := fact p (Fin.last H) i x
  [(f,false),(f,good M x)]

def stepCodes (n a H : Nat) :
    Numbering (Fin H × Index H × ClaimGame.Triple n a) (ClaimGame.challenges n a H) :=
  (Numbering.fin H).prod ((Numbering.fin (width H)).prod (ClaimGame.triples n a))

def finalCodes (n a H : Nat) :
    Numbering (Index H × Cell n a) (width H * ClaimGame.cellCount n a) :=
  (Numbering.fin (width H)).prod (ClaimGame.cells n a)

def tableau (H p : Nat) (u : Word) : Form (count n a H p) :=
  block (Numbering.fin (width H)) (startClause M p u false) ++
  (block (Numbering.fin (width H)) (startClause M p u true) ++
  (block (stepCodes n a H) (stepClause M p) ++
   block (finalCodes n a H) (finalClause M p)))

def formula (H p : Nat) (w : Word) := tableau M H p (prefixOf w)

end ATL.Complexity.ATSVerifier
