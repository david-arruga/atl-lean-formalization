import ATL.Complexity.SATSlotMatch

/-! Plug a guarded match visitor into the live child scan. -/
namespace ATL.Complexity.SATSlotScan
open Encoding SATBankTape SATLive SATSlotNode SATSlotRule SATChoices
open TypeElimination Voting DecisionLink

def machine (A : Programs) := SATChildAny.machine (SATSlotMatch.machine A).2

variable (x : FormulaInput) (v : Word)
def row (w : Word) := pick (closure x.tree) w

theorem typed (reach : SATBankLoop.Reachable x v) {j : Nat} {w : Word}
    (hit : (masks (SATTableCounter.dim x))[j]? = some w) (live : v[j]? = some true) :
    IsType x.tree (· ∈ row x w) := by
  obtain ⟨i,_,e,_⟩ := SATLiveIndex.index x v live hit
  have h := (SATBankLoop.invariant x reach).2.subset
    (List.getElem_mem (l := rows x v) i.isLt)
  rw [e] at h
  exact isType_of_mem h

variable (p d : Word) (A : Programs) (G : Guards) (C : Nat)

def Ready := ∀ u w : Word, (masks (SATTableCounter.dim x))[u.length]? = some w →
  v[u.length]? = some true →
  Implements x (SATMembership.ink x p (SATSnapshot.bank v d))
    (SATMembership.ink x w (SATSnapshot.bank v u)) A G C

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (i : Fin (rows x v).length) (cur : SATLiveChecks.Current x v d p i)
    (z : RootProfile x.tree) (ok : Correct x G z) (impl : Ready x v p d A G C) :
    let s := SATChildView.clean (atRow x p v d)
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length
        (SATSlotMatch.budget (encodeFormula x).length C),
      Call (machine A) (-3) s t
        (chooseSuccessor x.tree (rows x v)[i.val] z (rows x v)).isSome (-3) s := by
  obtain ⟨j,hj,e,_⟩ := SATLiveIndex.index x v cur.live cur.mask
  have eq : i = j := Fin.ext (cur.index.trans hj.symm)
  have dense : (pick (masks (SATTableCounter.dim x)) v).map (row x) = rows x v :=
    SATChoices.transfer _ _ _
  rw [eq,e,chooseSuccessor,List.isSome_find?]
  have any (f : SATSlotRule.Row x → Bool) : (rows x v).any f =
      (pick (masks (SATTableCounter.dim x)) v).any (f ∘ row x) := by rw [← dense,List.any_map]
  rw [any]
  apply SATChildAny.call _ _ _ _ _ _ _ (SATBankLoop.invariant x reach).1
  intro u w hit live
  exact SATSlotMatch.call x p w _ _ A G C pos (width (List.mem_of_getElem? cur.mask))
    (width (List.mem_of_getElem? hit)) (typed x v reach cur.mask cur.live)
    (typed x v reach hit live) z ok (impl u w hit live)

end ATL.Complexity.SATSlotScan
