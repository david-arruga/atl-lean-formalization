import ATL.Encoding.RelationChoiceSerial
import ATL.Complexity.WorkSpace

/-! Isolate the missing log-space writer. It must output a word with
a local presentation certificate, with no hypothesis about acceptance. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity Circular ClaimGame

variable {n a : Nat} (M : Machine n a) (k : Nat)

def height (w : Word) := horizon (bits w.length ((w.length+2)^k))

def instanceArena (w : Word) := arena M (M.circle (height k w) w)

theorem semantic {L : Language} (h : M.DecidesWithin L (fun n => (n+2)^k))
    (w : Word) (back : Bool) :
    related (instanceArena M k w) back .root ↔ L w := by
  rw [instanceArena,claim,← query_iff]
  exact reduction M h w

def presents (w z : Word) :=
  ∃ (p : Block.Positive) (q r : Nat) (X : Serial.Graph p q) (Y : Serial.Graph p r),
    z = pair.bits (Serial.instanceOf X Y) ∧
    Nonempty (Presentation (instanceArena M k w) .root X Y)

def language (K : Nat) (back : Bool) (z : Word) := (limited K z back).1 = some true

theorem transfer {L : Language} (h : M.DecidesWithin L (fun n => (n+2)^k))
    {w z : Word} (pres : presents M k w z) (K : Nat) (pos : 0 < K) (back : Bool) :
    language K back z ↔ L w := by
  obtain ⟨p,q,r,X,Y,rfl,⟨P⟩⟩ := pres
  have cap : ∀ z, decode (pair.bits (Serial.instanceOf X Y)) = some z → z.left.players.val ≤ K := by
    rw [(decoded _ (Serial.instanceOf X Y)).mpr rfl]
    rintro z h
    cases h
    exact pos
  rw [language,limited_eq K _ back cap,erase_meter,Serial.comparison,presentation P]
  exact semantic M k h w back

/-- The outstanding hypothesis asks for one output function for both
modes, for each fixed source machine and exponent. -/
def Writers :=
  ∀ {n a : Nat} (M : Machine n a) (k : Nat),
    ∃ f, LogSpaceMap f ∧ ∀ w, presents M k w (f w)

theorem hard_of_writers (writer : Writers) (K : Nat) (pos : 0 < K) (back : Bool) :
    PHard (language K back) := by
  rintro L ⟨k,n,a,M,h⟩
  obtain ⟨f,map,g⟩ := writer M k
  exact ⟨f,map,fun w => transfer M k h (g w) K pos back⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph
