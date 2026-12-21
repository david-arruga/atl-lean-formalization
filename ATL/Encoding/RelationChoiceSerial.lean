import ATL.Encoding.RelationChoiceClaim
import ATL.Encoding.RelationPipelineLower

/-! A local interface for a future numbered writer. Repeated neighbours
and repeated representatives are allowed. The start and every reachable
choice must be covered, with correct cross-graph label comparison. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open Serial
variable {S : Type} {A : S → Type} {p : Block.Positive} {q r : Nat}
  (G : Arena S A) (s : S) (X : Graph p q) (Y : Graph p r)

def covers (f : Fin q → Vertex A) :=
  ∀ i v, edge G (f i) v ↔ ∃ j ∈ X.next i, f j = v

structure Presentation where
  left : Fin q → Vertex A
  right : Fin r → Vertex A
  startLeft : left X.start = .base s false
  startRight : right Y.start = .base s true
  labels : ∀ i j, label G (left i) = label G (right j) ↔
    ∀ a : Fin p.val, (X.labels i)[a.val] = true ↔ (Y.labels j)[a.val] = true
  edgesLeft : covers G X left
  edgesRight : covers G Y right

variable {G s X Y}

theorem imageStep (f : Fin q → Vertex A) (g : Fin r → Vertex A)
    (a : covers G X f) (b : covers G Y g) (R : Fin q → Fin r → Prop) (h : Serial.step X Y R)
    (T : Rel A) (e : ∀ i j, R i j → T (f i) (g j))
    (i j) (u : R i j) : matchesStep G T (f i) (g j) := by
  intro v hv
  obtain ⟨k,hk,rfl⟩ := (a i v).mp hv
  obtain ⟨l,hl,t⟩ := h u k hk
  exact ⟨g l,(b j _).mpr ⟨l,hl,rfl⟩,e _ _ t⟩

theorem preimageStep (f : Fin q → Vertex A) (g : Fin r → Vertex A)
    (a : covers G X f) (b : covers G Y g) (T : Rel A)
    (h : ∀ i j, T (f i) (g j) → matchesStep G T (f i) (g j)) :
    Serial.step X Y (fun i j => T (f i) (g j)) := by
  intro i j e k hk
  obtain ⟨v,hv,t⟩ := h i j e (f k) ((a i _).mpr ⟨k,hk,rfl⟩)
  obtain ⟨l,hl,rfl⟩ := (b j v).mp hv
  exact ⟨l,hl,t⟩

theorem presentation (P : Presentation G s X Y) (back : Bool) :
    Serial.related X Y back ↔ related G back s := by
  constructor
  · rintro ⟨R,a,l,h,b⟩
    let T : Rel A := fun u v => ∃ i j, R i j ∧ P.left i = u ∧ P.right j = v
    have e (i j) (g : R i j) : T (P.left i) (P.right j) := ⟨i,j,g,rfl,rfl⟩
    refine ⟨T,?_,X.start,Y.start,a,P.startLeft,P.startRight⟩
    rintro u v ⟨i,j,g,rfl,rfl⟩
    exact ⟨(P.labels i j).mpr (l g),
      imageStep _ _ P.edgesLeft P.edgesRight R h T e i j g,
      fun t => imageStep _ _ P.edgesRight P.edgesLeft _ (b t) (fun v u => T u v)
        (fun j i => e i j) j i g⟩
  · rintro ⟨T,h,a⟩
    refine ⟨fun i j => T (P.left i) (P.right j),?_,?_,?_,?_⟩
    · change T (P.left X.start) (P.right Y.start)
      rwa [P.startLeft,P.startRight]
    · exact fun i j e => (P.labels i j).mp (h _ _ e).1
    · exact preimageStep _ _ P.edgesLeft P.edgesRight T (fun _ _ g => (h _ _ g).2.1)
    · exact fun t => preimageStep _ _ P.edgesRight P.edgesLeft (fun v u => T u v)
        (fun _ _ g => (h _ _ g).2.2 t)

theorem encoded (P : Presentation G s X Y) (back : Bool) :
    (limited 1 (pair.bits (instanceOf X Y)) back).1 = some true ↔ safe G s :=
  (one_player X Y back).trans ((presentation P back).trans (reflects G back s))

end ATL.Encoding.Listed.Relation.ChoiceGraph
