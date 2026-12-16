import ATL.Complexity.FrozenLoop

/-! Enter the safety loop from the ordinary top operand. For strong until,
assume the aligned operand pair. Both calls erase their spent layer. -/
namespace ATL.Complexity.FrozenFinish
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (a : Tape 21) (g t : Report x.states.val) (n : Nat)

open FrozenGate
variable (c : Vector Bool x.players.val)

def beginSafe (_ : Symbol 21) (b : Bool) := (freeze b false true,true)
def erase (_ : Symbol 21) (b : Bool) : Symbol 21 × Bool := (.blank,b)

theorem clean : layer st empty (fun _ => .blank) = empty := by
  funext j; simp [layer,empty]

abbrev finish := DecisionSeq.follow FrozenLoop.machine (FrozenMap.machine erase)
abbrev machine := DecisionSeq.follow (FrozenMap.machine beginSafe) finish

def time (m : Nat) := m*FrozenLoop.budget m + 2*(2*m+2*(m*(m+1))+10)

theorem loop (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ d ≤ Q*FrozenLoop.budget N + (2*i+2*D+10),
      Call finish i (tape (store x st empty g t 0) (RegionSweep.layout x (r :: st))) d true i
        (base x (iter x r g t c Q :: st)) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  obtain ⟨d,u,p⟩ := FrozenLoop.call x i r st empty g t c h cap
  let v := iter x r g t c Q
  have q := FrozenMap.call x i v st l v empty (saved g t Q) (fun _ => .blank)
    erase (fun _ => rfl)
  rw [clean] at q
  rw [ReportSource.size x v st,← ReportSource.size x r st] at q
  exact ⟨_,Nat.add_le_add_right u _,DecisionSeq.pass p q⟩

theorem bound (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    Q*FrozenLoop.budget N + 2*(2*i+2*D+10) ≤ time N := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  have f := RegionTape.footprint x (r :: st) (by exact cap)
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  exact Nat.add_le_add (Nat.mul_le_mul_right _ q) (by omega)

theorem safetyCall (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ d ≤ time N, Call machine i (base x (r :: st)) d true i
      (base x (safety x c r Q :: st)) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  have p := FrozenMap.call x i r st l (safety x c r 0) empty (fun _ => .blank)
    (saved r (noneAt Q) 0) beginSafe (by intro j; simp [beginSafe,saved,noneAt,atS,safety])
  rw [clean] at p
  obtain ⟨d,u,q⟩ := loop x i (safety x c r 0) st r (noneAt Q) c h cap
  rw [FrozenGate.always] at q
  have b := bound x i r st c h cap
  rw [ReportSource.size x (safety x c r 0) st,← ReportSource.size x r st] at u
  exact ⟨_,by omega,DecisionSeq.pass p q⟩

theorem untilCall (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ d ≤ time N, Call finish i
      (tape (store x st empty g t 0) (RegionSweep.layout x (t :: st))) d true i
      (base x (reach x c g t Q :: st)) := by
  obtain ⟨d,u,p⟩ := loop x i (reach x c g t 0) st g t c h cap
  rw [untilEq] at p
  have b := bound x i (reach x c g t 0) st c h cap
  exact ⟨d,by omega,p⟩

theorem quintic (m : Nat) : time m ≤ 100*(m+2)^5 := by
  have a : 2*m+2*(m*(m+1))+10 ≤ 3*(m+2)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one]; omega
  have b := RegionNext.quartic m
  have p : (m+2)^2 ≤ (m+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have q : (m+2)^4 ≤ (m+2)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have f : FrozenLoop.budget m ≤ 87*(m+2)^4 := by
    unfold FrozenLoop.budget FrozenGate.time; omega
  have z := Nat.mul_le_mul (show m ≤ m+2 by omega) f
  rw [Nat.mul_left_comm,Nat.mul_comm (m+2),← Nat.pow_succ] at z
  change m*FrozenLoop.budget m ≤ 87*(m+2)^5 at z
  unfold time; omega

end ATL.Complexity.FrozenFinish
