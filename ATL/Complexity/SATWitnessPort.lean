import ATL.Complexity.SATWitnessScan

/-! Once the continuation address is known, the direction filter
needs a single restoring guard, even for an escape obligation. -/
namespace ATL.Complexity.SATWitnessPort
open Encoding SATRegisterAddress SATSlotCoverage SATVoteGuard SATWitnessTrigger
open SATAdapterPorts SATMatrixTape SATProfileStrip TypeElimination.Voting

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
local notation "m" => List.length (slots x.tree)

def target : Slot x.players x.atoms :=
  match e with
  | .reach c a b => (c,.until c a b)
  | .escape c a => (c,.always c a)

def sign := match e with
  | .reach .. => true
  | .escape .. => false

theorem atSlot (ds : List Nat) (j : Index x) (eq : (slots x.tree)[j.val] = target x e) :
    hit x e ds =
      (let v := SATProfileGuard.votes x.players m ds
       let c := (slots x.tree)[j.val].1
       if sign x e then decide (positive c v j.val) else decide (negative c v j.val)) := by
  have same (l : Index x) : (slots x.tree)[l.val] = target x e ↔ l = j := by
    refine ⟨fun h => SATSlotCoverage.unique x l j ?_,by rintro rfl; exact eq⟩
    rw [request,request,h,eq]
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp only [target] at same <;>
    simp [hit,sign,List.any_eq_true,same]

theorem guard (pos : 0 < x.players) (k : Nat) (a b : SATCanvas.Ink)
    {j : Index x} {i : Nat} {g : Bool} (addr : Address x j i g)
    (eq : (slots x.tree)[j.val] = target x e) :
    SATMatrixLogic.Runs (programs g (sign x e)) i
      (board (store x k) (SATRegisterTape.tape x a b SATPins.empty))
      (hit x e (code (m+m) x.players k)) (SATAdapterGuard.cost (encodeFormula x).length) := by
  have q := implements x k pos a b g i addr.enabled (sign x e)
  rw [SATProfileGuard.guards,SATRankIndex.index x i g addr.enabled j addr.key,
    SATVoteDecode.coal] at q
  rw [atSlot x e _ j eq]
  exact q

end ATL.Complexity.SATWitnessPort
