import ATL.Complexity.DirectoryPrefix

/-! The first table is located by row number, independently of the
pointed state. No table bits are required for directory acceptance. -/
namespace ATL.Complexity.TableHandoff
open Encoding Block DecisionLink DecisionSeq DirectoryPrefix TapeReader

theorem complete (w : Word) :
    ∃ t ≤ 24*(w.length+2)^2, machine.FirstHalt w t (parse w).isSome ∧
      ∀ r, parse w = some r →
        (machine.run w t).head + (r.length : Int) = w.length ∧
        (machine.run w t).tape = Machine.initialTape w :=
  first_halt (reads w)

theorem prefix_inP : InP (fun w => (parse w).isSome = true) := by
  apply InP.of_bound (T := fun n => 24*(n+2)^2) _ 24 2 (fun _ => Nat.le_refl _)
  refine ⟨_,_,machine,fun w => ?_⟩
  obtain ⟨t,le,halt,_⟩ := complete w
  exact ⟨t,le,_,halt,Iff.rfl⟩

def first (x : GameInput) : Fin x.states.val := ⟨0,x.states.property⟩

def remaining (x : GameInput) : Word :=
  let y := x.rows (first x)
  (tableBlock x.states.val y.menus).bits y.next ++
    (((List.finRange x.states.val).drop 1).flatMap (fun i => (x.rows i).bits) ++ putTree x.formula [])

theorem encoded (x : GameInput) : parse (encodeGame x) = some (remaining x) := by
  apply (exact_parse ..).mpr
  refine ⟨x.players,x.atoms,x.states,x.start,(x.rows (first x)).labels,(x.rows (first x)).menus,?_⟩
  have e : List.finRange x.states.val = first x :: (List.finRange x.states.val).drop 1 := by
    have t := List.drop_eq_getElem_cons (l := List.finRange x.states.val) (i := 0)
      (by simp [x.states.property])
    rw [List.drop_zero,List.getElem_finRange] at t
    exact t
  rw [encodeGame,seq_bits,e,List.flatMap_cons]
  simp only [remaining,word,GamePrefix.word,GameHeaders.bits,rowBlock,GameRow.bits,index,
    List.append_assoc,← putIndex_append,List.nil_append]

theorem capacity (x : GameInput) :
    fits (x.rows (first x)).menus ((remaining x).length / indexWidth x.states.val) = true := by
  rw [rowCapacity,remaining,List.length_append,tableBlock_length]
  exact Nat.le_add_right ..

theorem reject {w : Word} (h : parse w = none) : modelCheck w = false := by
  cases e : modelCheck w with
  | false => rfl
  | true =>
    obtain ⟨x,rfl,_⟩ := (modelCheck_iff w).mp e
    rw [encoded] at h
    contradiction

end ATL.Complexity.TableHandoff
