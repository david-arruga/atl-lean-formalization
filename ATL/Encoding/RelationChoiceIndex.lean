import ATL.Encoding.RelationChoiceWitness
import ATL.Complexity.ClaimSize

/-! Number branch tags by the existing transition count. Three copies
of the states and three copies of the tags cover all graph vertices. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Numbering Circular

abbrev Tag (n a H : Nat) := Sigma (Choice (n := n) (a := a) (H := H))

abbrev TagBlocks (n a H : Nat) :=
  (Index H × Symbol a × Fin n) ⊕ (Unit ⊕ Unit) ⊕
    ((Fin (H+1) × Index H × Cell n a) × Triple n a) ⊕
    ((Fin H × Index H × Triple n a) × Branch)

variable {n a H : Nat}

def tagPack : Tag n a H → TagBlocks n a H
  | ⟨.root,i⟩ => .inl i
  | ⟨.win,i⟩ => .inr (.inl (.inl i))
  | ⟨.lose,i⟩ => .inr (.inl (.inr i))
  | ⟨.claim t j x,i⟩ => .inr (.inr (.inl ((t,j,x),i)))
  | ⟨.challenge t j v,i⟩ => .inr (.inr (.inr ((t,j,v),i)))

def tagUnpack : TagBlocks n a H → Tag n a H
  | .inl i => ⟨.root,i⟩
  | .inr (.inl (.inl i)) => ⟨.win,i⟩
  | .inr (.inl (.inr i)) => ⟨.lose,i⟩
  | .inr (.inr (.inl ((t,j,x),i))) => ⟨.claim t j x,i⟩
  | .inr (.inr (.inr ((t,j,v),i))) => ⟨.challenge t j v,i⟩

def tags (n a H : Nat) : Numbering (Tag n a H) (entryCount n a H) :=
  let c := (fin (H+1)).prod ((fin (width H)).prod (cells n a))
  let d := (fin H).prod ((fin (width H)).prod (triples n a))
  let r := ClaimGame.choices (Node.root (n := n) (a := a) (H := H))
  let tail := (c.prod (triples n a)).sum (d.prod branches)
  let ids := r.sum ((unit.sum unit).sum tail)
  by
    rw [entryCount, Nat.add_assoc]
    exact ids.transport tagPack tagUnpack
      (by rintro ⟨s,i⟩; cases s <;> rfl)
      (by rintro (_ | ((_ | _) | (_ | _))) <;> rfl)

variable {S : Type} {A : S → Type}

def vertexPack : Vertex A → (S × Three) ⊕ (Sigma A × Three)
  | .base s false => .inl (s,.inl ())
  | .base s true => .inl (s,.inr (.inl ()))
  | .ask s none => .inl (s,.inr (.inr ()))
  | .pin s i false => .inr (⟨s,i⟩,.inl ())
  | .pin s i true => .inr (⟨s,i⟩,.inr (.inl ()))
  | .ask s (some i) => .inr (⟨s,i⟩,.inr (.inr ()))

def vertexUnpack : (S × Three) ⊕ (Sigma A × Three) → Vertex A
  | .inl (s,.inl _) => .base s false
  | .inl (s,.inr (.inl _)) => .base s true
  | .inl (s,.inr (.inr _)) => .ask s none
  | .inr (⟨s,i⟩,.inl _) => .pin s i false
  | .inr (⟨s,i⟩,.inr (.inl _)) => .pin s i true
  | .inr (⟨s,i⟩,.inr (.inr _)) => .ask s (some i)

def vertices {q r : Nat} (x : Numbering S q) (y : Numbering (Sigma A) r) :
    Numbering (Vertex A) (q*3+r*3) :=
  ((x.prod three).sum (y.prod three)).transport vertexPack vertexUnpack
    (by rintro (⟨_,_ | _⟩ | ⟨_,_ | _⟩ | ⟨_,_,_ | _⟩) <;> rfl)
    (by rintro (⟨_,_ | (_ | _)⟩ | ⟨_,_ | (_ | _)⟩) <;> rfl)

def numberedVertices (n a H : Nat) := vertices (states n a H) (tags n a H)

end ATL.Encoding.Listed.Relation.ChoiceGraph
