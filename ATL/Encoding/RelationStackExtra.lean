import ATL.Encoding.RelationStackWide

/-! The prefix may use additional lanes, even if they contain data
when control passes to the evaluator. Neither the verdict nor the
sweep count depends on them. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {Q I R J : Type}

def extendControl (D : Controller Q I) : Controller Q (I ⊕ J) where
  start := D.start
  input b := Sum.elim (D.input b) (fun _ => none)
  answer := D.answer
  rule p v :=
    let z := D.rule p (fun i => v (.inl i))
    (z.1,protect z.2)

theorem extended_first {D : Controller Q I} {p s d b} (h : First D p s d b)
    (f : Data J) : First (extendControl D) p (joinData s f) d b := by
  induction h with
  | stop halt => exact .stop halt
  | more live _ ih =>
    refine .more live ?_
    simp only [extendControl,protect_eq]
    exact ih

variable (A : Stage Q LoadPC (Port ⊕ J))

def Produces (K : Nat) (back : Bool) (w : Word) (d : Nat) :=
  let s := initialData (chain A (extendControl loaded)) w
  match Validation.permitted K w with
  | none => Reject A A.start s d
  | some z => ∃ f : Data J, Transfer A A.start s d loaded.start
      (joinData (initialData loaded (VM.code z back).reverse) f)

theorem inP_of_producer {q j : Nat} (pc : Numbering Q q) (extra : Numbering J j)
    (ok : Aligned (chain A (extendControl loaded))) (K : Nat) (back : Bool) (k : Nat)
    (gen : ∀ w : Word, ∃ d ≤ (w.length+2)^k, Produces A K back w d) :
    InP (ChoiceGraph.language K back) := by
  apply membership _ ok _ (k+1+4) _
    (pc.sum (copyCode.sum (pcCode.sum bitCode))) ((Numbering.fin 15).sum extra)
  intro w
  obtain ⟨d,le,h⟩ := gen w
  have bound := prefix_bound le
  unfold Produces at h
  have eq := VM.Pipeline.observed K back w
  unfold VM.Pipeline.target at eq
  unfold ChoiceGraph.language
  rw [← eq]
  cases e : Validation.permitted K w with
  | none =>
    rw [e] at h
    exact ⟨d,by omega,false,rejected _ h,by simp [VM.Pipeline.result]⟩
  | some z =>
    rw [e] at h
    obtain ⟨f,path⟩ := h
    have size := transfer_fits path (initial_fits _ _) (.inl 10)
    rw [pending_eq] at size
    change (VM.code z back).reverse.length ≤ w.length+d at size
    rw [List.length_reverse] at size
    obtain ⟨t,c,g⟩ := loaded_first (VM.code z back)
    refine ⟨d+t,by omega,_,transfer _ _ path (extended_first g f),?_⟩
    rw [(generated z back).1]
    change _ ↔ Physical.scan (Physical.place [VM.decision z back]) = _
    rw [Physical.top]
    simp

def finalQuery (J : Type) :=
  framedStage Framed.write loaded.start (protect (J := J) routeOut)

theorem final_query (z : Instance) (back : Bool) (f : Data J) :
    Transfer (finalQuery J) (finalQuery J).start (joinData (queryBank z back) f)
      (Cell.readTime (z.left.start,z.point)+2) loaded.start
      (joinData (initialData loaded (VM.code z back).reverse) f) := by
  let i : Key z.left.states.val z.states.val := (z.left.start,z.point)
  let o := (rounds (Initial.left z) (Initial.right z) back
    (z.left.states.val*z.states.val)).reverse
  have g := framed_script (Framed.read {} [] [] z.states.val i.1.val i.2.val o)
    loaded.start (protect routeOut) f
  rw [protect_eq,route_out] at g
  rw [show Framed.bits z.states.val i.1.val i.2.val = (Expr.read i).bits addr by
    rw [Expr.bits,rowMajor]; rfl] at g
  rw [VM.code,VM.program,List.reverse_append]
  exact g

theorem splice_reject {B : Stage Q R I} {S : Type} (C : Stage R S I)
    {p s d} (h : Reject B p s d) : Reject (splice B C) (.inl p) s d := by
  induction h with
  | stop halt => exact .stop halt
  | @more _ _ _ q a live step _ ih =>
    refine Reject.more (q := .inl q) (a := a) live ?_ ih
    simp [splice,step]

theorem through_query (z : Instance) (back : Bool) (f : Data J) :
    let D := chain (finalQuery J) (extendControl loaded)
    First D D.start (joinData (queryBank z back) f) (pointSweeps z back) (VM.decision z back) :=
  transfer _ _ (final_query z back f) (extended_first (loaded_generated z back) f)

end ATL.Encoding.Listed.Relation.StackSweep
