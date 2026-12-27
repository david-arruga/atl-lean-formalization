import ATL.Complexity.BlockPrimitiveSyntax
import ATL.Complexity.PortOutput

/-! A total binary companion to the formula embedding. The primitive
source grammar has no negation tag. Reject noncanonical input, even
if the same bytes would be a legal formula in the core grammar. -/
namespace ATL.Complexity.BlockWriter.Primitive
open Encoding ATL.Block.Paper ATSPromise ATSPromise.Checked ATSRetained.Family
variable {k p : Nat}

open Classical in
noncomputable def total (w : Word) := if valid w then convert w else [false]

theorem totalTimed : HardWriter.Timed total := by
  let C := source 0 0 0
  have h : Emit C id := input C (some ATSOracleTape.Setup.Axis.word)
  obtain ⟨a,m,t⟩ := dimension h
  obtain ⟨b,n,v⟩ := dimension t
  have hp := fun i => (atoms i).property
  have shape : Test C FlatSAT.shape :=
    (Test.bit a).both ((Test.bit b).both (Syntax.tree m n hp v))
  have ok : Test C valid :=
    shape.both (FlatSAT.everyTest m n hp v (P:=fun _ => allowed)
      (FlatSAT.tagTest (FlatSAT.probes m n hp v) false false true).neg)
  have e : Emit C total :=
    Marker.chooseWord ok (StackPort.output h timed) (fixed _ _)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp e)
  rw [total,if_neg (show ¬valid [] from fun h => Bool.false_ne_true h.1.1)]
  decide

theorem total_eq (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    total (inputWord f) = outputWord f := by
  rw [total,if_pos (validWord f pos)]
  exact onTree (wire f) pos

def sourceLanguage (pos : 0 < k) (w : Word) :=
  ∃ b, ∃ f : Expr (Fin k) (Fin b), w = inputWord f ∧ Sat pos f

theorem total_iff (pos : 0 < k) (w : Word) :
    Marker.Single.language k (total w) ↔ sourceLanguage pos w := by
  constructor
  · intro h
    have ok : valid w := by
      apply Classical.byContradiction
      intro bad
      rw [total,if_neg bad] at h
      obtain ⟨⟨v,e⟩,_⟩ := h
      cases k <;> simp [putHeader] at e
    obtain ⟨r,b,hr,f,rfl⟩ := reading ok
    rw [total_eq hr] at h
    have e : r = k := ((Marker.Single.headers k ⟨r,1,tree f⟩).mp h.1).1
    subst r
    exact ⟨b,f,rfl,(correct pos f).mp h⟩
  · rintro ⟨b,f,rfl,h⟩
    rw [total_eq pos]
    exact (correct pos f).mpr h

theorem reduction (pos : 0 < k) :
    HardWriter.Reduces (sourceLanguage pos) (Marker.Single.language k) :=
  ⟨total,totalTimed,total_iff pos⟩

end ATL.Complexity.BlockWriter.Primitive
