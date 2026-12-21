import ATL.Encoding.RelationChoiceIndex
import ATL.Encoding.RelationChoiceLabels

/-! Enumerate each local menu in its existing order. The extra question
comes first, and occurs only at a left existential base. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Vertex

variable {S : Type} {A : S → Type} {q r : Nat}
  (G : Arena S A) {size : S → Nat} (codes : ∀ s, Numbering (A s) (size s))

def offers (s : S) (f : A s → Vertex A) :=
  List.ofFn fun i => f ((codes s).decode i)

theorem mem_offers (s : S) (f : A s → Vertex A) (v : Vertex A) :
    v ∈ offers codes s f ↔ ∃ i, v = f i := by
  rw [offers,List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨_,h.symm⟩,fun ⟨i,h⟩ => ⟨(codes s).encode i,by simp [h]⟩⟩

def neighbours : Vertex A → List (Vertex A)
  | .base s b =>
    if G.all s then offers codes s (fun i => pin s i b)
    else
      let xs := offers codes s (fun i => ask s (some i))
      if b then xs else ask s none :: xs
  | .ask s c => offers codes s (fun j => pin s j (flag G s c j))
  | .pin s i b => [base (G.step s i) b]

theorem mem_neighbours (x v : Vertex A) :
    v ∈ neighbours G codes x ↔ edge G x v := by
  cases x with
  | base s b =>
    cases b <;> cases h : G.all s <;> simp [neighbours,edge,h,mem_offers]
  | ask s c => simp [neighbours,edge,mem_offers]
  | pin s i b => simp [neighbours,edge]

variable (ids : Numbering (Vertex A) q) (marks : Numbering (Sigma A) r)
  (s : S)

def graph (b : Bool) : Serial.Graph ⟨r+1,Nat.succ_pos _⟩ q where
  start := ids.encode (base s b)
  labels i := Vector.ofFn (color marks (label G (ids.decode i)))
  next i := (neighbours G codes (ids.decode i)).map ids.encode
  serial i := by
    obtain ⟨v,h⟩ := serial G (ids.decode i)
    rw [List.length_map]
    exact List.length_pos_of_mem ((mem_neighbours G codes _ v).mpr h)

theorem covered (b : Bool) :
    covers G (graph G codes ids marks s b) ids.decode := by
  intro i v
  change _ ↔ ∃ j ∈ (neighbours G codes (ids.decode i)).map ids.encode, ids.decode j = v
  rw [← mem_neighbours G codes]
  constructor
  · intro h
    exact ⟨ids.encode v,List.mem_map.mpr ⟨v,h,rfl⟩,ids.decode_encode v⟩
  · rintro ⟨j,h,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    simpa using hu

def certify : Presentation G s (graph G codes ids marks s false)
    (graph G codes ids marks s true) where
  left := ids.decode
  right := ids.decode
  startLeft := ids.decode_encode _
  startRight := ids.decode_encode _
  labels i j := by
    change _ ↔ ∀ a : Fin (r+1), (Vector.ofFn (color marks (label G (ids.decode i))))[a.val] =
      true ↔ (Vector.ofFn (color marks (label G (ids.decode j))))[a.val] = true
    simp only [Vector.getElem_ofFn,Fin.eta]
    exact color_eq marks _ _
  edgesLeft := covered G codes ids marks s false
  edgesRight := covered G codes ids marks s true

variable {n a H : Nat} (M : Machine n a) (B : ClaimGame.Board n a H)

abbrev vertexCount (n a H : Nat) := stateCount n a H * 3 + entryCount n a H * 3

def sideGraph (b : Bool) :=
  graph (arena M B) ClaimGame.choices (numberedVertices n a H) (tags n a H) .root b

def certificate : Presentation (arena M B) .root (sideGraph M B false) (sideGraph M B true) :=
  certify (arena M B) ClaimGame.choices (numberedVertices n a H) (tags n a H) .root

def output := pair.bits (Serial.instanceOf (sideGraph M B false) (sideGraph M B true))

theorem output_iff (back : Bool) :
    (limited 1 (output M B) back).1 = some true ↔ Wins M B .root := by
  rw [output,Serial.one_player,presentation (certificate M B),claim]

def reductionWord (k : Nat) (w : Word) := output M (M.circle (height k w) w)

theorem reduction_presents (k : Nat) (w : Word) :
    presents M k w (reductionWord M k w) :=
  ⟨_,_,_,_,_,rfl,⟨certificate M (M.circle (height k w) w)⟩⟩

theorem reduction_iff {k : Nat} {L : Language}
    (h : M.DecidesWithin L (fun m => (m+2)^k)) (K : Nat) (pos : 0 < K) (back : Bool) (w : Word) :
    language K back (reductionWord M k w) ↔ L w :=
  transfer M k h (reduction_presents M k w) K pos back

end ATL.Encoding.Listed.Relation.ChoiceGraph
