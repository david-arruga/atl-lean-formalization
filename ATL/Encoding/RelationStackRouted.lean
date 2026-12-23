import ATL.Encoding.RelationStackSuffix
import ATL.Encoding.ArrivalStackUnique

/-! A local program may use a private bank while the caller saves
additional stacks. One sweep observes the final state. A second
sweep can then route any of the saved or active lanes. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {Q R J : Type}

def routed (P : Local.Program Q) (p : Q) (next : R) (a : Plan (Port ⊕ J)) :=
  let D := before P p (fun _ => blank) (fun _ _ => ((),identityPlan))
  splice (extendStage D) (sendTo next a)

variable (P : Local.Program Q) (next : R) (a : Plan (Port ⊕ J)) (f : Data J)

theorem routed_run {x y : Local.State Q} {d : Nat} (eq : Local.run P d x = y)
    (last : P.final y.pc = true)
    (live : ∀ j, j < d → P.final (Local.run P j x).pc = false) :
    let D := routed P x.pc next a
    Transfer D D.start (joinData (pack x.data) f) (d+2) next
      (apply a (joinData (pack y.data) f)) := by
  have g := before_run P x.pc (fun _ => blank) (fun _ _ => ((),identityPlan))
    x d (by rwa [eq]) live
  rw [eq] at g
  exact splice_run _ _ (d := d+1) (e := 1) (extended_transfer g f)
    (sent next a (joinData (pack y.data) f))

theorem routed_local {x y : Local.State Q} {d : Nat}
    (h : Local.run P d x = y ∧
      ∀ j, P.final (Local.run P j x).pc = true ↔ d ≤ j) :
    let D := routed P x.pc next a
    Transfer D D.start (joinData (pack x.data) f) (d+2) next
      (apply a (joinData (pack y.data) f)) := by
  apply routed_run P next a f h.1
  · rw [← h.1]
    exact (h.2 d).mpr (Nat.le_refl _)
  · exact fun j lt => Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_gt lt ((h.2 j).mp e))

theorem bank_injective {x y : Local.State Q} (h : Local.install x = Local.install y) :
    pack x.data = pack y.data := by
  have g := congrArg (fun z => z.tapes) h
  have atLane (s : Local.State Q) (i : Port) :
      pack (Local.install s).tapes i = Physical.place (pack s.data i) := by
    unfold pack
    split <;> rfl
  funext i
  apply Physical.injective
  rw [← atLane,← atLane,g]

theorem routed_physical {x y : Local.State Q} {d : Nat}
    (h : (Driver.localTape P).First (Local.install x) (2*d) (Local.install y)) :
    let D := routed P x.pc next a
    Transfer D D.start (joinData (pack x.data) f) (d+2) next
      (apply a (joinData (pack y.data) f)) := by
  obtain ⟨_,eq,last,live⟩ := duration P h
  rw [show 2*d/2 = d by omega] at eq last live
  rw [bank_injective eq]
  exact routed_run P next a f rfl last live

end ATL.Encoding.Listed.Relation.StackSweep
