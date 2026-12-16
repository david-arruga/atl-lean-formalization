import ATL.Complexity.FrozenSweep

/-! Synchronized maps on the top frame and its frozen companion.
The tail of the companion can be arbitrary. -/
namespace ATL.Complexity.FrozenMap
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)


open FrozenTrack
def left {q : Nat} (st : List (Report q)) : Int :=
  -3-((q+1+(RegionTape.cells st).length : Nat) : Int)

theorem origin : L = left st := by
  rw [ReportSource.start,RegionTape.origin,ReportSource.size,left]

def layer {q : Nat} (st : List (Report q)) (a : Tape 21) (f : Fin q → Symbol 21) : Tape 21 :=
  fun j => if h : left st ≤ j ∧ j < left st+q then f ⟨(j-left st).toNat,by omega⟩ else a j

theorem atBit {q : Nat} (ys : List (Report q)) (a : Tape 21) (f : Fin q → Symbol 21)
    (j : Fin q) : layer ys a f (left ys+j.val) = f j := by
  rw [layer,dif_pos (by omega)]
  congr 1; apply Fin.ext; simp; omega

def patch (f : Symbol 21 → Bool → Symbol 21 × Bool) (z : FrozenTrack.Cell) :=
  let v := f (shadow z) (source z == .input true)
  let y := active z
  pack v.1 (pack (RegionBuffer.ink y) (RegionSwap.replace (RegionBuffer.inner y) v.2))

abbrev machine (f : Symbol 21 → Bool → Symbol 21 × Bool) := FrozenSweep.trip false (patch f)

theorem call (h : i < N) (t : Report Q) (a : Tape 21) (g k : Fin Q → Symbol 21)
    (f : Symbol 21 → Bool → Symbol 21 × Bool)
    (eq : ∀ j, f (g j) (atS r j) = (k j,atS t j)) :
    Call (machine f) i (tape (layer st a g) (RegionSweep.layout x (r :: st)))
      (2*i+2*D+10) true i (tape (layer st a k) (RegionSweep.layout x (t :: st))) := by
  have b := ReportSource.gap x r st
  apply FrozenSweep.framed x i r st false (patch f) h t _ _ Q (by omega)
  apply FrozenSweep.call
  · intro j l u
    let n : Fin Q := ⟨(j-L).toNat,by omega⟩
    rw [← show L+n.val = j by unfold n; simp; omega]
    have e := ReportSource.bit x r st n.val n.isLt
    have read : (RegionTape.layout x (r :: st) (L+n.val) == .input true) = atS r n := by
      rw [e]; cases atS r n <;> rfl
    constructor
    · rw [src,e]; exact nofun
    · simp only [patch,src,read]
      simp only [active,shadow,tape,unpack]
      rw [origin,atBit,atBit,eq,← origin x r st]
      simp only [pin,tape,RegionBuffer.ink,RegionBuffer.inner,unpack,atS,
        RegionSwap.replaceAt x r st t n.val n.isLt]
  · rw [src,ReportSource.separator]; rfl
  · intro j le
    have l : ¬ (left st ≤ j ∧ j < left st+Q) := by rw [← origin x r st]; omega
    simp only [layer,dif_neg l,pin,tape,RegionSwap.same x r st t j le]

end ATL.Complexity.FrozenMap
