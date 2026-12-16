import ATL.Complexity.RegionCommit

/-! A physical X instruction on the widened indexed tape. The same
predecessor pass can also take an iteration argument for G or U. -/
namespace ATL.Complexity.RegionNext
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

abbrev machine := DecisionSeq.follow RegionRound.machine RegionCommit.machine

def time (n : Nat) := 2*n+1+n*RegionRound.budget n+(2*n+2*(n*(n+1))+10)

theorem call (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ time N, Call machine i (RegionSweep.layout x (r :: st)) t true i
      (RegionSweep.layout x (RegionPass.next x c r :: st)) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  have f := RegionTape.footprint x (r :: st) (by exact cap)
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have mul := Nat.mul_le_mul_right (RegionRound.budget N) q
  obtain ⟨t,a,p⟩ := RegionSweep.call x i r st c h cap
  have z := RegionCommit.call x i r st (RegionPass.next x c r) l
  exact ⟨_,by unfold time; omega,DecisionSeq.pass p z⟩

theorem quartic (n : Nat) : time n ≤ 80*(n+2)^4 := by
  have q : 2*(n+2)^2 ≤ (n+2)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have a : RegionRound.budget n ≤ 70*(n+2)^3 := by
    have e : 2*n+9 ≤ 3*(n+2)^2 := by simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
    unfold RegionRound.budget
    omega
  have b := Nat.mul_le_mul (show n ≤ n+2 by omega) a
  rw [Nat.mul_left_comm,Nat.mul_comm (n+2),← Nat.pow_succ] at b
  change n*RegionRound.budget n ≤ 70*(n+2)^4 at b
  have c : 2*n+1+(2*n+2*(n*(n+1))+10) ≤ 5*(n+2)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  have d : (n+2)^2 ≤ (n+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold time; omega

theorem handles (h : CounterCriterion.Site x i (.next c))
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 80*(N+2)^4, Call machine i (RegionSweep.layout x (r :: st)) t true i
      (RegionSweep.layout x (⟨CounterRegions.pass x (encodeGame x) c r.bits (fun _ z => z),0,0⟩ :: st)) := by
  obtain ⟨t,a,p⟩ := call x i r st c (.inl h) cap
  rw [CounterRegions.exactNext x (by simp) c r]
  exact ⟨t,Nat.le_trans a (quartic N),p⟩

end ATL.Complexity.RegionNext
