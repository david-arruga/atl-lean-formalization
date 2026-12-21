import ATL.Encoding.RelationStream
import ATL.Encoding.RelationLimited

namespace ATL.Encoding.Listed.Relation.Reader

abbrev Body (k p : Block.Positive) :=
  Σ q : Block.Positive, Fin q.val × (Fin q.val → Row k.val p.val q.val)

def assemble (k p : Block.Positive) (x : Body k p) (m : Vector Bool k.val)
    (y : Body k p) : Instance :=
  ⟨⟨k,p,x.1,x.2.1,x.2.2⟩,m,y.1,y.2.1,y.2.2⟩

def stackImage (z : Instance) : Logs :=
  ⟨(Wire.frame.bits z.left).reverse, z.mask.toList.reverse,(bodyBits (rhs z)).reverse⟩

theorem image_eq (k p : Block.Positive) (x : Body k p) (m : Vector Bool k.val) (y : Body k p) :
    save .right ((bodyField k p).bits y)
      (save .mask m.toList (save .left ((bodyField k p).bits x)
        (save .left (Field.positive.bits p) (save .left (Field.positive.bits k) {})))) =
      stackImage (assemble k p x m y) := by
  rw [← save_append,← save_append]
  simp only [save,List.append_nil]
  rfl

theorem parse_iff (K : Nat) (w : Word) (s : PC × Word × Logs) :
    parse K w = some s ↔ ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
      s = (.done,[],stackImage z) := by
  unfold parse rest part
  simp only [Option.bind_eq_some_iff,Option.filter_eq_some_iff]
  constructor
  · rintro ⟨⟨k,t⟩,⟨hk,le⟩,⟨p,u⟩,hp,⟨x,v⟩,hx,⟨m,r⟩,hm,⟨y,d⟩,hy,h⟩
    dsimp only at hk le hp hx hm hy h
    cases d with
    | cons => contradiction
    | nil =>
      cases h
      refine ⟨assemble k p x m y,?_,of_decide_eq_true le,?_⟩
      · rw [(Field.positive.exactRead ..).mp hk,(Field.positive.exactRead ..).mp hp,
          ((bodyField k p).exactRead ..).mp hx,((Field.labels ..).exactRead ..).mp hm,
          ((bodyField k p).exactRead ..).mp hy,List.append_nil]
        change _ = (Field.positive.bits k ++ (Field.positive.bits p ++ (bodyField k p).bits x)) ++ _
        rw [List.append_assoc,List.append_assoc]
        rfl
      · exact congrArg (fun o => (PC.done,([] : Word),o)) (image_eq k p x m y)
  · rintro ⟨⟨⟨k,p,q,i,f⟩,m,r,j,g⟩,rfl,le,rfl⟩
    let x : Body k p := ⟨q,i,f⟩
    let y : Body k p := ⟨r,j,g⟩
    let v := m.toList ++ (bodyField k p).bits y
    let u := (bodyField k p).bits x ++ v
    let t := Field.positive.bits p ++ u
    refine ⟨(k,t),⟨(Field.positive.exactRead ..).mpr ?_,decide_eq_true le⟩,
      (p,u),Field.positive.roundTrip ..,(x,v),(bodyField k p).roundTrip ..,
      (m,(bodyField k p).bits y),(Field.labels ..).roundTrip ..,
      (y,[]),((bodyField k p).exactRead ..).mpr (by simp),?_⟩
    · change (Field.positive.bits k ++ (Field.positive.bits p ++ (bodyField k p).bits x)) ++ v = _
      rw [List.append_assoc,List.append_assoc]
    · exact congrArg (fun o => atPC .done [] o) (image_eq k p x m y)

def wanted (K : Nat) (w : Word) : State :=
  ((decode w).filter (fun z => decide (z.left.players.val ≤ K))).map
    fun z => (.done,[],stackImage z)

theorem parse_eq (K : Nat) (w : Word) : parse K w = wanted K w := by
  apply Option.ext
  intro s
  rw [parse_iff,wanted,Option.map_eq_some_iff]
  simp only [Option.filter_eq_some_iff,decide_eq_true_eq,decoded,and_assoc]
  simp [eq_comm]

end ATL.Encoding.Listed.Relation.Reader
