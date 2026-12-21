import ATL.Encoding.RelationLanguage

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q)

/-- Length of the body including its state count and designated state. -/
def body : Nat :=
  q+1 + indexWidth q + q*(p.val+k.val) + 2*(source X).menuEntries +
    (source X).memberships*(1+indexWidth q)

def bodyBits :=
  Field.positive.bits (source X).states ++ ((Field.dest q).bits X.start ++
    (Wire.rows k p (source X).states).bits X.rows)

theorem body_length : (bodyBits X).length = body X := by
  have e : ((Wire.rows k p (source X).states).bits X.rows).length =
      q * (p.val + k.val) + 2*(source X).menuEntries +
      (source X).memberships * (1 + indexWidth q) := Wire.rows_length (source X)
  simp only [bodyBits,body,List.length_append,Field.positive,Field.dest,Block.positive,
    Block.index,putHeader_length,putIndex_length,List.length_nil,e]
  change q+1 + _ = _
  omega

variable (z : Instance)

theorem length :
    (pair.bits z).length = z.left.players.val + 1 + (z.left.atoms.val+1) +
      body (lhs z) + z.left.players.val + body (rhs z) := by
  rw [← body_length,← body_length]
  change (Field.positive.bits z.left.players ++
    (Field.positive.bits z.left.atoms ++ bodyBits (lhs z)) ++
    (z.mask.toList ++ bodyBits (rhs z))).length = _
  simp [Field.positive,Block.positive,putHeader_length]
  omega

structure Fits (B : Nat) : Prop where
  states : q ≤ B
  menus : (source X).menuEntries ≤ B
  members : (source X).memberships ≤ B
  players : k.val ≤ B
  atoms : p.val ≤ B

theorem small (B : Nat) (h : body X ≤ B) (a : k.val ≤ B) (b : p.val ≤ B) :
    Fits X B := by
  rw [body,Nat.mul_add (source X).memberships,Nat.mul_one] at h
  constructor <;> omega

theorem both : Fits (lhs z) (pair.bits z).length ∧ Fits (rhs z) (pair.bits z).length := by
  rw [length]
  constructor <;> apply small <;> omega

theorem probe_bound (back : Bool) :
    probes (lhs z) (rhs z) (selected z) back ≤
    2*(pair.bits z).length^(2*z.left.players.val+4) := by
  obtain ⟨x,y⟩ := both z
  exact probes_le _ _ _ _ _ x.states y.states x.menus y.menus

end ATL.Encoding.Listed.Relation
