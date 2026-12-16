import ATL.Complexity.FullDispatch

/-! A single first-halt theorem for modelCheck on every binary word.
Invalid input stops at validation. All six constructors are executed
on valid input, with time charged for the entire stack computation. -/
namespace ATL.Complexity.FullDecision
open Encoding DecisionLink DecisionSeq FullDriver FullBoot RowOffsets
open IndexedDecision (budget cost)

abbrev readout := wide IndexedDecision.readout
abbrev core := follow (wide DualIndex.machine) (follow (driver FullDispatch.control) readout)
abbrev validate := wide (AlphabetLift.extend 36 WordValidator.machine)
abbrev machine := follow FullBoot.machine (follow validate core)
abbrev time := RegionTime.time 113 5

theorem canonical (x : GameInput) :
    let w := encodeGame x
    ∃ t ≤ budget w.length (113*(w.length+2)^5), ∃ i v,
      Call core 0 (wrap (Machine.initialTape w)) t x.check i v := by
  obtain ⟨t,a,y⟩ := DualIndex.call x
  obtain ⟨u,c,g⟩ := compiled (FullDispatch.steps x)
  obtain ⟨v,d,j,z,f⟩ := RegionAnswer.readout x (RegionEval.eval x x.formula)
  rw [RegionEval.same] at f
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).nodes
  have := Nat.mul_le_mul_right (113*((encodeGame x).length+2)^5)
    (show x.formula.decode.nodeCount ≤ (encodeGame x).length by omega)
  exact ⟨t+(u+v),by unfold budget; omega,j,_,pass (preserve y)
    (pass g (preserve (RowTrack.call (marks x) f)))⟩

theorem total (w : Word) :
    ∃ t ≤ time w.length, machine.FirstHalt w t (modelCheck w) := by
  obtain ⟨t,le,i,v,f,post⟩ := WordValidator.call w
  have z := AlphabetLift.call 36 f
  rw [AlphabetLift.initial] at z
  have y := preserve z
  have a := FullBoot.call w
  cases e : GameScan.valid w with
  | false =>
    rw [e] at y
    have no : decodeGame w = none := by
      cases h : decodeGame w with
      | none => rfl
      | some x =>
        have := (GameScan.valid_iff w).mpr ⟨x,(decodeGame_iff ..).mp h⟩
        exact False.elim (Bool.false_ne_true (e.symm.trans this))
    rw [modelCheck,no]
    exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.le_trans le (Nat.le_add_right ..)),
      (initial (pass a (fail core y))).1⟩
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e,AlphabetLift.initial] at y
    obtain ⟨x,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨u,l,j,s,g⟩ := canonical x
    rw [modelCheck,show decodeGame (encodeGame x) = some x by simp]
    exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add le l),(initial (pass a (pass y g))).1⟩

theorem sextic (m : Nat) : time m ≤ (224*3^6+113+25)*(m+2)^6 :=
  RegionTime.bound 113 5 m

theorem decides (w : Word) :
    ∃ t ≤ 163434*(w.length+2)^6, ∃ b, machine.FirstHalt w t b ∧
      (b = true ↔ ∃ x, w = encodeGame x ∧ x.game.toModel.Satisfies x.formula.decode x.start) := by
  obtain ⟨t,h,p⟩ := total w
  exact ⟨t,Nat.le_trans h (sextic _),_,p,modelCheck_iff w⟩

theorem membership : InP (fun w => modelCheck w = true) := by
  have result : DTime time (fun w => modelCheck w = true) := by
    refine ⟨_,_,machine,fun w => ?_⟩
    obtain ⟨t,l,p⟩ := total w
    exact ⟨t,l,_,p,Iff.rfl⟩
  exact InP.of_bound result _ _ sextic

end ATL.Complexity.FullDecision
