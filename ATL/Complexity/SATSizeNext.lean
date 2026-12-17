import ATL.Complexity.SATSizePrepare

/-! Composition on a clean live row. Size extraction and erasure
are internal to this controller. The profile visitor is a parameter. -/
namespace ATL.Complexity.SATSizeNext
open Encoding SATSizeLayout SATSizePrepare SATProfileLoop SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting SATLive

variable {q : Nat} (M : Machine q SATSizeLayout.width)
def machine := follow prepare (BooleanLink.machine (fun y _ => y) (SATProfileLoop.run (a := W) M) cleanup)
def clock (x : FormulaInput) (c : Nat) :=
  let n := (encodeFormula x).length
  let m := (slots x.tree).length
  cost n + (SATProfileLoop.clock (m+m) x.players c + release n)

variable (x : FormulaInput) (a b : SATCanvas.Ink) (c : Nat)
local notation "s" => SATRegisterTape.tape x a b SATPins.empty
local notation "m" => List.length (slots x.tree)

theorem call (f : List Nat → Bool) (visit : Visits (a := W) M s (m+m) x.players c f) :
    ∃ t ≤ clock x c, Call (machine M) (-3) (SATSizePrepare.initial x a b) t
      ((List.finRange ((m+m+1)^x.players)).all fun i =>
        f (SATProfileStrip.code (m+m) x.players i.val)) (-3) (SATSizePrepare.initial x a b) := by
  obtain ⟨_,ht,p⟩ := SATSizePrepare.build x a b
  obtain ⟨_,hu,q⟩ := SATProfileLoop.call (a := W) M s (m+m) x.players c f visit
  obtain ⟨_,hv,r⟩ := SATSizePrepare.clear x a b
  exact ⟨_,Nat.add_le_add ht (Nat.add_le_add hu hv),
    pass p (BooleanLink.call (fun y _ => y) q r)⟩

def row (x : FormulaInput) (w v d : Word) :=
  SATChildView.clean (atRow x w v d)

theorem nextTest (w v d : Word) (i : Fin (rows x v).length)
    (visit : Visits (a := W) M (row x w v d) (m+m) x.players c
      (SATProfileSearch.test x (rows x v)[i.val] (rows x v))) :
    let t := SATSizeLayout.board (row x w v d) (fun _ => .blank)
    ∃ k ≤ clock x c, Call (machine M) (-3) t k (SATLiveChecks.next x v i) (-3) t := by
  let p := SATMembership.ink x w (SATSnapshot.bank v d)
  let u := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits v)
  have e : SATRegisterTape.tape x p u SATPins.empty = row x w v d := by
    rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
    exact SATChildView.blank x w v d
  rw [← e] at visit
  have t := SATSizeNext.call M x p u c (SATProfileSearch.test x (rows x v)[i.val] (rows x v)) visit
  rw [SATProfileSearch.agrees,SATSizePrepare.initial,e,SATSizePrepare.empty] at t
  exact t

end ATL.Complexity.SATSizeNext
