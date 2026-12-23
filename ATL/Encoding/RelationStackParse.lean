import ATL.Encoding.RelationStackSplit

/-! Compile each serial command into two sweeps. The second sweep
executes the patch even when it is the identity. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation


variable {R : Type} (next : R)

abbrev ReaderPC := Reader.Serial.Mode ⊕ Reader.Serial.Mode × Bool

def logPlan : Plan Port := route fun i =>
  if i.val = 1 ∨ i.val = 2 ∨ i.val = 14 then some i else none

def logsOf (s : Stack.Bank Word) : Reader.Logs := ⟨s.left,s.out,s.right⟩

theorem log_plan (s : Stack.Bank Word) :
    apply logPlan (pack s) = pack (Split.boot (logsOf s)).2 := by
  rw [← pack_unpack (apply _ _)]
  rfl

def parseStage : Stage ReaderPC R Port where
  start := .inl .players
  input _ _ := none
  answer
    | .inl .bad => some false
    | _ => none
  rule
    | .inl p,v =>
      if p = .done then (.inr next,logPlan) else
        let z := Reader.Serial.dispatch p (unpack v)
        (.inl (.inr (z.pc,z.patch)),actions z.ops)
    | .inr (p,b),_ => (.inl (.inl p),actions (Reader.Serial.second b))

def parsed (c : Reader.Serial.Config) (n : Nat) (o : Option Reader.Logs) :=
  match o with
  | none => Reject (parseStage next) (.inl c.pc) (pack c.data) (2*n)
  | some l => Transfer (parseStage next) (.inl c.pc) (pack c.data) (2*n+1) next
      (pack (Split.boot l).2)

theorem parse_run (c : Reader.Serial.Config) (n : Nat) (o : Option Reader.Logs)
    (h : Reader.Serial.FirstStop c n o) : parsed next c n o := by
  induction n generalizing c with
  | zero =>
    have last : Reader.Serial.stop c.pc := h.finish
    have e : Reader.Serial.result c = o := h.output
    subst o
    obtain ⟨p,s⟩ := c
    change Reader.Serial.stop p = true at last
    cases p <;> try contradiction
    · change Transfer (parseStage next) (.inl .done) (pack s) 1 next
        (pack (Split.boot (logsOf s)).2)
      rw [← log_plan]
      exact .exit rfl rfl
    · exact Reject.stop rfl
  | succ n ih =>
    have live : Reader.Serial.stop c.pc = false := h.live 0 (by omega)
    have a : (parseStage next).answer (.inl c.pc) = none := by
      cases e : c.pc <;> rw [e] at live <;> first | rfl | contradiction
    have b : c.pc ≠ .done := by intro e; rw [e] at live; contradiction
    let z := Reader.Serial.dispatch c.pc (Stack.top c.data)
    have st : (parseStage next).rule (.inl c.pc) (column (pack c.data) 0) =
        (.inl (.inr (z.pc,z.patch)),actions z.ops) := by
      simp [parseStage,b,tops,z]
    have g := ih (Reader.Serial.step c) ⟨h.finish,h.output,fun j lt => h.live (j+1) (by omega)⟩
    unfold parsed at *
    cases o with
    | none =>
      rw [Nat.mul_succ]
      refine Reject.more a st (Reject.more rfl rfl ?_)
      rw [actions_eq,actions_eq]
      exact g
    | some l =>
      rw [Nat.mul_succ]
      refine Transfer.more a st (Transfer.more rfl rfl ?_)
      rw [actions_eq,actions_eq]
      exact g

end ATL.Encoding.Listed.Relation.StackSweep
