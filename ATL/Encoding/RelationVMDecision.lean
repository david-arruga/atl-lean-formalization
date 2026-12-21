import ATL.Encoding.RelationVMLinear

namespace ATL.Encoding.Listed.Relation.VM

variable {K : Nat}

def validate : Nat → Validation.State K → Validation.State K
  | 0,s => s
  | n+1,s => if Validation.stopped s then s else validate n (Validation.tick s)

theorem validate_eq (n : Nat) (s : Validation.State K) :
    validate n s = Validation.run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [validate]
    split
    · exact (Validation.fixed _ (by assumption) _).symm
    · exact ih _

/-- Executable composition. The validation and program execution
bounds do not charge generate. -/
def decideWord (K : Nat) (w : Word) (back : Bool) : Option Bool :=
  let v := validate (Validation.price K w.length) (Validation.start K w)
  (generate v back).bind evalCode

theorem decide_eq (K : Nat) (w : Word) (back : Bool) :
    decideWord K w back = (limited K w back).1 := by
  simp only [decideWord,validate_eq,Validation.deadline,writer]
  cases e : Validation.permitted K w with
  | none => exact ((Validation.noAnswer ..).mp e).symm
  | some z =>
    obtain ⟨rfl,hk,ok⟩ := (Validation.permitted_iff ..).mp e
    simp only [Option.map_some,Option.bind_some,code,eval_eq]
    rw [← Validation.Consumer.agree,Validation.finish,e]
    simp only [Validation.Consumer.observe,Validation.success,Validation.translated,
      Validation.Consumer.extract_eq,Validation.Consumer.onOutput]

theorem decides (K : Nat) (w : Word) (back b : Bool) :
    decideWord K w back = some b ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
        ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  rw [decide_eq,limited_iff]

end ATL.Encoding.Listed.Relation.VM
