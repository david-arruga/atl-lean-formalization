import ATL.Complexity.MarkerComplete

/-! Inspect the endpoint without assuming a composition rule for reductions. -/
namespace ATL.Complexity.StackPort.Tests
open Encoding Marker Marker.Single ATSRetained ATSRetained.Family

example {n a : Nat} (T : Transducer n a) {w : Word} {t : Nat} (h : T.FirstHalt w t) :
    let y := (program T).runFrom (start T w) t
    turn.Path (reverseState false (y.stacks (.inr (.inr ()))) []) (t+1)
      (reverseState true [] (T.output w t)) := by
  dsimp only
  rw [(finish T h).2]
  have p := turnPath (T.output w t).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at p
  exact p.mono (Nat.succ_le_succ (T.output_length w t))

example {n a : Nat} (M : Machine n a) (d : Nat) :
    Emit (source 0 0 0) (HardWriter.target M d) :=
  output (u:=id) (input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word))
    (HardFullWriter.timed M d)

example {n a : Nat} (M : Machine n a) (d k : Nat) :
    ∃ r b, ∃ T : Transducer r b, ∃ j : Nat, ∀ w, ∃ t ≤ (w.length+2)^j,
      T.FirstHalt w t ∧ T.output w t =
        SerialMaps.wide k (reduce (HardReduction.encode M w ((w.length+2)^d))) :=
  joined k M d

example (L : Language) (h : InEXPTIME L) : HardWriter.Reduces L (language 1) :=
  (complete (k:=1) (by decide)).2 L h

example {k : Nat} (pos : 0 < k) : InEXPTIME (language k) ∧
    ∀ L, InEXPTIME L → HardWriter.Reduces L (language k) :=
  complete pos

example {k : Nat} (w : Word) (h : language k w) :
    ∃ x : FormulaInput, w = encodeFormula x ∧ x.players = k ∧ x.atoms = 1 ∧
      FiniteSatisfiable x.tree.decode := (spec k w).mp h

end ATL.Complexity.StackPort.Tests
