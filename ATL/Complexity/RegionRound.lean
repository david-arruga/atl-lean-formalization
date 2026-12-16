import ATL.Complexity.RegionPrepend

/-! A query answer selects a writer. Both writers succeed. Only the
subsequent navigation answer decides whether to iterate. -/
namespace ATL.Complexity.RegionRound
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (c : Vector Bool x.players.val)
local notation "U" => Report.bits (RegionPass.next x c r)
local notation "S" => suffix x r st (U)
local notation "W" => RowSelect.clean x (r :: st)

abbrev keep := plain 1 ReturnPins.width
theorem retain {n : Nat} {M : Machine n ReturnPins.width} {u w : Inner} {j k : Int}
    {t : Nat} {b : Bool} (a : Tape 1) (p : Call M j u t b k w) :
    Call (lift keep M) j (tape a u) t b k (tape a w) := by
  have g := TrackProduct.call keep a p
  change Call (lift keep M) j (tape a u) t b k (tape a w) at g
  exact g

abbrev visit := PaintLink.choose RegionPrepend.machine (lift keep RestoringQuery.machine)
abbrev move (last : Bool) := lift keep (RowSelect.machine last)
abbrev loop := DecisionCycle.loop visit (move false)
abbrev machine := DecisionSeq.follow (move true) loop

def budget (n : Nat) := 63*(n+2)^3+6*(n+2)^2+2*n+9

theorem cost (h : i < N) (cap : st.length < x.formula.decode.nodeCount)
    (n : Nat) : RegionPrepend.cost i D Q n ≤ 6*(N+2)^2 := by
  have l := RegionTape.footprint x (r :: st) (by exact cap)
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  unfold RegionPrepend.cost
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one] at l ⊢
  omega

variable (s : Fin x.states.val)
local notation "V" => ReturnPins.input x s (r :: st)

theorem writeBit (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 63*(N+2)^3+6*(N+2)^2,
      Call visit i (tape (S (s.val+1)) (V)) t true i (tape (S s.val) (V)) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  obtain ⟨t,a,p⟩ := RestoringQuery.call x s i st c r h cap
  have q := retain (S (s.val+1)) p
  have z := RegionPrepend.call x i r st (U) (V) s.val s.isLt l (selected x r st s)
  exact ⟨_,Nat.add_le_add a (cost x i r st l cap s.val),PaintLink.call RegionPrepend.machine (b := (U)[s.val]) q z⟩

theorem run (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ (s.val+1)*budget N,
      Call loop i (tape (S (s.val+1)) (V)) t true i (tape (S 0) (W)) := by
  have site := (MaskSite.strategic x i c h).1
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr site)
  obtain ⟨j,lt⟩ := s
  induction j with
  | zero =>
    let y : Fin Q := ⟨0,lt⟩
    obtain ⟨t,a,p⟩ := writeBit x i r st c y h cap
    have q := retain (S 0) (RowTraversal.done x y i (r :: st) site rfl)
    refine ⟨_,?_,DecisionCycle.done p q⟩
    change t+1+(2*i+7) ≤ 1*budget N
    rw [Nat.one_mul]; unfold budget; omega
  | succ n ih =>
    let y : Fin Q := ⟨n+1,lt⟩
    let z : Fin Q := ⟨n,by omega⟩
    obtain ⟨t,a,p⟩ := writeBit x i r st c y h cap
    have q := retain (S (n+1))
      (RowTraversal.previous x y i (r :: st) site z rfl)
    obtain ⟨d,e,f⟩ := ih z.isLt
    refine ⟨_,?_,DecisionCycle.again p q f⟩
    change d ≤ (n+1)*budget N at e
    change _ ≤ (n+1+1)*budget N
    rw [Nat.succ_mul (n+1)]
    unfold budget at *
    omega

end ATL.Complexity.RegionRound
