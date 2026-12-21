import ATL.Encoding.RelationBody

namespace ATL.Encoding.Listed.Relation.Reader

variable {α : Type}

def part (f : Field α) (a : Port) (w : Word) (o : Logs)
    (next : α → Word → Logs → State) : State :=
  (f.run w).1.bind fun v => next v.1 v.2 (save a (f.bits v.1) o)

theorem partRun {C D B : Nat} {s : PC} {w : Word} {o : Logs} {a : Port} {f : Field α}
    {exit : α → PC} {next : α → Word → Logs → State}
    (h : Reads C s w o a f exit) (hw : w.length ≤ B)
    (g : ∀ x u l, (f.bits x).length + List.length u ≤ B →
      Trace D (atPC (exit x) u l) (next x u l)) :
    Trace (C+D) (atPC s w o) (part f a w o next) := by
  apply bindRead h
  · intro e; rw [part,e]; rfl
  · intro x r e; rw [part,e]; exact g x r _ (suffix hw e)

def close (w : Word) (o : Logs) : State :=
  match w with
  | [] => atPC .done [] o
  | _::_ => none

def rest (k : Block.Positive) (w : Word) (o : Logs) : State :=
  part Field.positive .left w o fun p t l =>
  part (bodyField k p) .left t l fun _ u m =>
  part (Field.labels _ k.property) .mask u m fun _ v n =>
  part (bodyField k p) .right v n fun _ => close

def parse (K : Nat) (w : Word) : State :=
  ((Field.positive.run w).1.filter (allowed K)).bind fun v =>
    rest v.1 v.2 (save .left (Field.positive.bits v.1) {})

def restCost (B : Nat) := (B+1)+(bodyCost B+((2*B+2)+(bodyCost B+1)))
def price (B : Nat) := (B+1)+restCost B

theorem restRun (k : Block.Positive) (B : Nat) (hk : k.val ≤ B)
    (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Trace (restCost B) (atPC (.atoms k.val 0) w o) (rest k w o) := by
  unfold rest restCost
  apply partRun (exit := fun p => .states ⟨.left,k.val,p.val⟩ 0) _ hw
  · intro p t l ht
    simp only [Field.positive,Block.positive,putHeader_length] at ht
    have hp : p.val ≤ B := by omega
    have hw' : t.length ≤ B := by omega
    apply partRun (bodyRun k p .left B hk hp t l hw') hw'
    intro x u m hu
    have hu' : u.length ≤ B := by omega
    apply partRun (exit := fun _ => .states ⟨.right,k.val,p.val⟩ 0) _ hu'
    · intro y v n hv
      have hv' : v.length ≤ B := by omega
      apply partRun (bodyRun k p .right B hk hp v n hv') hv'
      intro z r j _
      cases r <;> exact Trace.one rfl
    · exact Trace.more (maskRun k.val p.val k.property u m) (by omega)
  · exact Trace.more (atoms k.val w o) (by omega)

def boot (K : Nat) (w : Word) := atPC (.players K 0) w {}

theorem allWords (K : Nat) (w : Word) :
    Trace (price w.length) (boot K w) (parse K w) := by
  unfold price boot parse
  apply Trace.join (players K w {})
  cases e : (Field.positive.run w).1 with
  | none => exact Trace.refl _ _
  | some v =>
    obtain ⟨k,u⟩ := v
    have len := suffix (Nat.le_refl _) e
    simp only [Field.positive,Block.positive,putHeader_length] at len
    simp only [Option.filter]
    split
    · exact restRun k w.length (by omega) u _ (by omega)
    · exact Trace.refl _ _

end ATL.Encoding.Listed.Relation.Reader
