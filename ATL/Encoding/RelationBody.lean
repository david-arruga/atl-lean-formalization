import ATL.Encoding.RelationHeaders

namespace ATL.Encoding.Listed.Relation.Reader
open ScanCost

variable {α : Type} {β : α → Type}

def dependent (f : Field α) (g : ∀ x, Field (β x)) : Field (Sigma β) where
  bits z := f.bits z.1 ++ (g z.1).bits z.2
  run w := step (f.run w) fun x t => step ((g x).run t) fun y => success ⟨x,y⟩
  bounded w := compose (f.bounded w) fun x t => compose ((g x).bounded t) fun _ _ => success_bound ..
  exactRead w z r := by
    obtain ⟨x,y⟩ := z
    simp only [erase,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨a,t⟩,e,⟨b,u⟩,h,j⟩
      cases j
      dsimp only at h
      rw [(f.exactRead ..).mp e,((g a).exactRead ..).mp h,List.append_assoc]
    · rintro rfl
      rw [List.append_assoc]
      exact ⟨(_,_),f.roundTrip ..,(_,_),(g x).roundTrip ..,rfl⟩

theorem dependentRun {a : Port} {C D : Nat} {w : Word} {o : Logs}
    {f : Field α} {g : ∀ x, Field (β x)} {p r : PC} {q : α → PC}
    (h : Reads C p w o a f q)
    (j : ∀ x u l, (f.bits x).length + List.length u ≤ w.length →
      Reads D (q x) u l a (g x) (fun _ => r)) :
    Reads (C+D) p w o a (dependent f g) (fun _ => r) := by
  apply bindRead h
  · intro e; simp only [dependent,erase,e,Option.bind_none,target]
  intro x t e
  have b := j x t (save a (f.bits x) o) (suffix (Nat.le_refl _) e)
  unfold Reads at b
  simp only [dependent,erase,e,Option.bind_some]
  cases y : ((g x).run t).1 with
  | none => rw [y] at b; exact b
  | some z =>
    rw [y] at b
    simp only [Option.bind_some,success,target,save_append]
    exact b

def leave (e : Env) : PC :=
  match e.side with
  | .left => .mask e.k e.p 0
  | _ => .eof

theorem clear (e : Env) (d w : Word) (o : Logs) :
    Trace (d.length+1) (atPC (.clear e d) w o) (atPC (leave e) w o) := by
  induction d with
  | nil => obtain ⟨a,k,p⟩ := e; cases a <;> exact Trace.one rfl
  | cons _ d ih => exact Trace.next rfl ih

variable (k p : Block.Positive)

def payload (q : Block.Positive) :=
  (Field.dest q.val).pair (Wire.rows k p q)

def bodyField := dependent Field.positive (payload k p)

def payloadCost (B : Nat) := (6*B+2)+((2*B+2)+rowsCost B)+(B+1)
def bodyCost (B : Nat) := (B+1)+payloadCost B

theorem payloadRun (a : Port) (q : Block.Positive) (B : Nat)
    (hk : k.val ≤ B) (hp : p.val ≤ B) (cap : q.val ≤ B)
    (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (payloadCost B) (afterStates ⟨a,k.val,p.val⟩ q) w o a (payload k p q)
      (fun _ => leave ⟨a,k.val,p.val⟩) := by
  let e : Env := ⟨a,k.val,p.val⟩
  have hq := q.property
  have d := width_le q.val hq
  have b := prepareRun e w o (q.val-1)
  rw [Nat.sub_add_cancel hq] at b
  have idx : Reads (2*B+2) (.index (.point ⟨e,q.val⟩) (ceiling q.val) [] []) w o a
      (Field.dest q.val) (fun _ => .rows ⟨e,q.val⟩ (ceiling q.val)) :=
    Trace.more (indexRun (.point ⟨e,q.val⟩) o q.val hq w) (by omega)
  have f : Reads ((2*B+2)+rowsCost B) (.index (.point ⟨e,q.val⟩) (ceiling q.val) [] [])
      w o a (payload k p q) (fun _ => .clear e (ceiling q.val)) :=
    pairRun idx (fun u l hu => rows a k.val p.val q.val B hq cap hk p.property hp u l (by omega))
  unfold Reads payloadCost
  apply Trace.join ((b.more (show 6*q.val+2 ≤ 6*B+2 by omega)).join f)
  cases ((payload k p q).run w).1 with
  | none => exact Trace.refl _ _
  | some v =>
    exact (clear e (ceiling q.val) v.2 (save a ((payload k p q).bits v.1) o)).more
      (by rw [ceiling_length]; omega)

theorem bodyRun (a : Port) (B : Nat) (hk : k.val ≤ B) (hp : p.val ≤ B)
    (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (bodyCost B) (.states ⟨a,k.val,p.val⟩ 0) w o a (bodyField k p)
      (fun _ => leave ⟨a,k.val,p.val⟩) := by
  unfold bodyField bodyCost
  apply dependentRun (q := afterStates ⟨a,k.val,p.val⟩)
  · exact Trace.more (states ⟨a,k.val,p.val⟩ w o) (by omega)
  intro q u l h
  simp only [Field.positive,Block.positive,putHeader_length] at h
  exact payloadRun k p a q B hk hp (by omega) u l (by omega)

end ATL.Encoding.Listed.Relation.Reader
