import ATL.Encoding.RelationStackCodes

/-! A polynomial bound on routed stack steps suffices for one-tape
membership. The proof uses fixed finite codes for lanes and control. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity
variable {I Q : Type} {q i : Nat} (D : Controller Q I)

inductive First : Q → Data I → Nat → Bool → Prop
  | stop {p s b} (halt : D.answer p = some b) : First p s 0 b
  | more {p s d b} (live : D.answer p = none)
      (rest : First (D.rule p (column s 0)).1 (apply (D.rule p (column s 0)).2 s) d b) :
      First p s (d+1) b

theorem simulate {p s d b m} (path : First D p s d b) (h : fits s m) :
    DoubleSweep.First (program D) (home p) (columns s 0 m) d b := by
  induction path generalizing m with
  | stop halt => exact .stop halt
  | @more p s d b live rest ih =>
    refine .more live ?_
    rw [step_eq D p s m h]
    exact ih (grows h _)

def machine (pc : Numbering Q q) (idx : Numbering I i) :=
  DoubleSweep.machine (program D) (codes pc idx)

variable (pc : Numbering Q q) (idx : Numbering I i)

theorem halt (ok : Aligned D) {w d b} (path : First D D.start (initialData D w) d b) :
    (machine D pc idx).FirstHalt w (DoubleSweep.cost w.length d) b := by
  have r := simulate D path (initial_fits D w)
  rw [input_eq D ok] at r
  exact DoubleSweep.first_halt (program D) (codes pc idx) r

theorem membership (ok : Aligned D) (L : Language) (k : Nat)
    (dec : ∀ w : Word, ∃ d ≤ (w.length+2)^k, ∃ b,
      First D D.start (initialData D w) d b ∧ (b = true ↔ L w))
    (states : Numbering Q q) (lanes : Numbering I i) : InP L := by
  apply DoubleSweep.membership (program D) L k _ (codes states lanes)
  intro w
  obtain ⟨d,h,b,path,ans⟩ := dec w
  have r := simulate D path (initial_fits D w)
  rw [input_eq D ok] at r
  exact ⟨d,h,b,r,ans⟩

end ATL.Encoding.Listed.Relation.StackSweep
