import ATL.Complexity.SparseNext
import ATL.Encoding.RegionEval

/-! Materialize the truth vector once per occurrence. Unrestricted
strategic nesting, with one counter solve per temporal occurrence. -/
namespace ATL.Complexity.SparseEval
open Encoding

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Tree" => InputFormula x.players.val x.atoms.val
def read {q : Nat} (v : Vector Bool q) (i : Fin q) := v[i.val]

def eval : Tree → Vector Bool Q
  | .atom a => Vector.ofFn fun i => (x.rows i).labels[a.val]
  | .neg f => (eval f).map (!·)
  | .disj f g => Vector.zipWith Bool.or (eval f) (eval g)
  | .next c f => SparseNext.region x.game (read c) (read (eval f))
  | .always c f => SparseTemporal.safety x.game (read c) (read (eval f))
  | .until c f g =>
    let guard := eval f
    let goal := eval g
    SparseTemporal.untilRegion x.game (read c) (read goal) (read guard)

theorem correct (f : Tree) : (fun i => read (eval x f) i = true) = x.game.toModel.region f.decode := by
  induction f with
  | atom a =>
    funext s
    simp only [eval,read,Vector.getElem_ofFn]; rfl
  | neg f ih =>
    rw [eval,InputFormula.decode,Model.region,← ih]
    funext s
    simp [read]
  | disj f g ih jh =>
    rw [eval,InputFormula.decode,Model.region,← ih,← jh]
    funext s
    simp [read]
  | next c f ih =>
    rw [eval,InputFormula.decode,Model.region,← ih]
    funext s
    exact propext (SparseNext.correct x.game (read c) (read (eval x f)) s)
  | always c f ih =>
    rw [eval,InputFormula.decode,Model.region,← ih]
    funext s
    apply propext
    exact (SparseTemporal.always x.game (read c) (read (eval x f)) s).trans
      (x.game.toModel.safe_iff_layer _ _ s)
  | «until» c f g ih jh =>
    rw [eval,InputFormula.decode,Model.region,← ih,← jh]
    funext s
    apply propext
    exact (SparseTemporal.untilCorrect x.game (read c) (read (eval x g)) s (read (eval x f))).trans
      (x.game.toModel.reachUntil_iff_layer _ _ _ s)

theorem semantic (f : Tree) (s : Fin Q) :
    (eval x f)[s.val] = true ↔ x.game.toModel.Satisfies f.decode s :=
  Iff.of_eq (congrFun ((correct x f).trans (x.game.toModel.region_eq_satisfies _)) s)

theorem agree (f : Tree) : eval x f = (RegionEval.eval x f).bits := by
  apply Vector.ext
  intro i h
  exact Bool.eq_iff_iff.mpr ((semantic x f ⟨i,h⟩).trans (RegionEval.semantic x f ⟨i,h⟩).symm)

end ATL.Complexity.SparseEval
