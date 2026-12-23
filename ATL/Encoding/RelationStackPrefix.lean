import ATL.Encoding.RelationStackInstall
import ATL.Encoding.RelationPipelineVerdict
import ATL.Encoding.RelationChoiceLower

/-! A finite generator only needs to bound its own steps. The number
of bits in the reversed program follows from synchronous lane growth. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM

variable {Q R I : Type}

theorem transfer_fits {A : Stage Q R I} {p s d q v m}
    (path : Transfer A p s d q v) (h : fits s m) : fits v (m+d) := by
  induction path generalizing m with
  | exit => exact grows h _
  | @more _ _ d _ a _ _ _ _ _ ih =>
    rw [show m+(d+1) = m+1+d by omega]
    exact ih (grows h a)

inductive Reject (A : Stage Q R I) : Q → Data I → Nat → Prop
  | stop {p s} (halt : A.answer p = some false) : Reject A p s 0
  | more {p s d q a} (live : A.answer p = none)
      (step : A.rule p (column s 0) = (.inl q,a))
      (rest : Reject A q (apply a s) d) : Reject A p s (d+1)

theorem rejected {A : Stage Q R I} (B : Controller R I) {p s d}
    (h : Reject A p s d) : First (chain A B) (.inl p) s d false := by
  induction h with
  | stop halt => exact .stop halt
  | more live step _ ih =>
    refine .more live ?_
    simp only [chain,step]
    exact ih

abbrev LoadPC := Copies.PC ⊕ VM.PC ⊕ Bool

variable (A : Stage Q LoadPC Port)

theorem with_loader {p s d w m} (h : fits s m)
    (r : Transfer A p s d loaded.start (initialData loaded w.reverse)) :
    ∃ t ≤ 8*d+7*m+4, First (chain A loaded) (.inl p) s t (StackSweep.result w) := by
  have le := transfer_fits r h 10
  rw [pending_eq] at le
  change w.reverse.length ≤ m+d at le
  rw [List.length_reverse] at le
  obtain ⟨e,b,path⟩ := loaded_first w
  exact ⟨_,by omega,transfer _ _ r path⟩

def Generates (K : Nat) (back : Bool) (w : Word) (d : Nat) :=
  let s := initialData (chain A loaded) w
  match Validation.permitted K w with
  | none => Reject A A.start s d
  | some z => Transfer A A.start s d loaded.start
      (initialData loaded (VM.code z back).reverse)

theorem generated_run {K back w d} (h : Generates A K back w d) :
    ∃ t ≤ 8*d+7*w.length+4, ∃ b,
      First (chain A loaded) (chain A loaded).start (initialData (chain A loaded) w) t b ∧
        (b = true ↔ ChoiceGraph.language K back w) := by
  unfold Generates at h
  have eq := VM.Pipeline.observed K back w
  unfold VM.Pipeline.target at eq
  unfold ChoiceGraph.language
  rw [← eq]
  cases e : Validation.permitted K w with
  | none =>
    rw [e] at h
    exact ⟨d,by omega,false,rejected loaded h,by simp [VM.Pipeline.result]⟩
  | some z =>
    rw [e] at h
    obtain ⟨t,le,path⟩ := with_loader A (initial_fits _ _) h
    refine ⟨t,le,_,path,?_⟩
    rw [(generated z back).1]
    change _ ↔ Forward.Physical.scan (Forward.Physical.place [VM.decision z back]) = _
    rw [Forward.Physical.top]
    simp

theorem prefix_bound {m k d : Nat} (h : d ≤ (m+2)^k) :
    8*d+7*m+4 ≤ (m+2)^(k+1+4) := by
  have a : (m+2)^k ≤ (m+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : m+2 ≤ (m+2)^(k+1) := by
    simpa using Nat.pow_le_pow_right (n := m+2) (by omega) (show 1 ≤ k+1 by omega)
  rw [Nat.pow_add (m+2) (k+1) 4]
  exact Nat.le_trans (show _ ≤ (m+2)^(k+1)*16 by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ m+2 by omega) 4))

theorem inP_of_generator {q : Nat} (pc : Numbering Q q)
    (ok : Aligned (chain A loaded)) (K : Nat) (back : Bool) (k : Nat)
    (gen : ∀ w : Word, ∃ d ≤ (w.length+2)^k, Generates A K back w d) :
    InP (ChoiceGraph.language K back) := by
  apply membership _ ok _ (k+1+4) _
    (pc.sum (copyCode.sum (pcCode.sum bitCode))) (Numbering.fin 15)
  intro w
  obtain ⟨d,le,h⟩ := gen w
  obtain ⟨t,b,r⟩ := generated_run A h
  exact ⟨t,Nat.le_trans b (prefix_bound le),r⟩

/-- The empty cap rejects before a single sweep, including on empty input. -/
def zeroStage : Stage Unit LoadPC Port where
  start := ()
  input _ := blank
  answer _ := some false
  rule _ _ := (.inl (),identityPlan)

theorem zero_generates (back : Bool) (w : Word) : Generates zeroStage 0 back w 0 := by
  unfold Generates
  cases e : Validation.permitted 0 w with
  | none => exact .stop rfl
  | some z =>
    have h := ((Validation.permitted_iff ..).mp e).2.1
    exact False.elim (Nat.not_lt_of_ge h z.left.players.property)

theorem zero_inP (back : Bool) : InP (ChoiceGraph.language 0 back) :=
  inP_of_generator zeroStage Numbering.unit (fun _ => Or.inl (fun _ => rfl)) 0 back 0
    (fun w => ⟨0,Nat.zero_le _,zero_generates back w⟩)

end ATL.Encoding.Listed.Relation.StackSweep
