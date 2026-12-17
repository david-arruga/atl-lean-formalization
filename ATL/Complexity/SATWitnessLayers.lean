import ATL.Complexity.SATWitnessChildren

/-! Synchronous witness iteration. Both words have one bit per live
row. During a pass the input stays fixed until all outputs are ready. -/
namespace ATL.Complexity.SATWitnessLayers
open Encoding TypeElimination.Voting SATWitnessDirections SATWitnessChildren

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (rs : List (SATSlotRule.Row x))

def update (prev : Word) (i : Fin rs.length) :=
  let ds := selected x e
  decide (e.claim ∈ rs[i.val]) && (decide (e.goal ∈ rs[i.val]) ||
    (e.pending rs[i.val] && !ds.isEmpty && ds.all (child x rs prev i)))

def step (prev : Word) : Word := List.ofFn (update x e rs prev)
def buffers : Nat → Word × Word
  | 0 => (List.replicate rs.length false,List.replicate rs.length false)
  | h+1 =>
    let old := (buffers h).1
    (step x e rs old,old)

theorem sizes (h : Nat) :
    (buffers x e rs h).1.length = rs.length ∧ (buffers x e rs h).2.length = rs.length := by
  induction h with
  | zero => simp [buffers]
  | succ h ih => simp [buffers,step,ih.1]

theorem grow (prev : Word) (i : Fin rs.length) :
    update x e rs prev i = Eventuality.growWith x.tree e rs (Eventuality.directions x.tree e)
      (fun j => SATWitnessChildren.read prev j.val) i := by
  unfold update Eventuality.growWith
  dsimp only
  rw [nonempty,every]

theorem layer (h : Nat) (i : Fin rs.length) :
    SATWitnessChildren.read (buffers x e rs h).1 i.val = Eventuality.layer x.tree e rs h i := by
  induction h generalizing i with
  | zero => simp [buffers,SATWitnessChildren.read,i.isLt,Eventuality.layer]
  | succ h ih =>
    have eq : (fun j : Fin rs.length => SATWitnessChildren.read (buffers x e rs h).1 j.val) =
        Eventuality.layer x.tree e rs h := funext ih
    rw [buffers]
    change SATWitnessChildren.read (step x e rs _) i.val = _
    rw [SATWitnessChildren.read,step,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    simp only [Option.getD_some,Fin.eta]
    rw [grow,eq]
    rfl

def check (i : Fin rs.length) := SATWitnessChildren.read (buffers x e rs rs.length).1 i.val

theorem correct (i : Fin rs.length) :
    check x e rs i = true ↔ ∃ h, Eventuality.Witness x.tree e rs h i := by
  rw [check,layer]
  exact Eventuality.hasWitness_iff ..

end ATL.Complexity.SATWitnessLayers
