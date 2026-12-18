import ATL.Complexity.HardStream
import ATL.Complexity.UnaryOutput

/-! A physical accumulator in slot three. Its frame lets successive
additions reuse both operands from the original power computation. -/
namespace ATL.Complexity.HardAccumulator
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream
variable {c k n a : Nat} {w : Word} {t : Tape}

def power (k : Nat) := ClockPower.slot (ClockPower.odd k)
def work (k : Nat) := ClockPower.slot (!(ClockPower.odd k))

def Read (c : Nat) (w : Word) (t : Tape) (j x : Nat) :=
  ∃ xs, xs.length = widthAt c w ∧ Stores t (offset c j w) xs ∧ value xs = x

structure Stage (M : Transducer n 1) (c : Nat) (w : Word) (t : Tape)
    (budget total : Nat) : Prop where
  done : ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
    (M.run w v).head = offset c 4 w ∧ M.output w v = [] ∧ M.space w v ≤ budget ∧
    Valid c 5 w (M.run w v).tape ∧ Transfer.Unchanged c 3 3 w t (M.run w v).tape ∧
    Read c w (M.run w v).tape 3 total

theorem sources (s : ClockPower.Ready c k w t) :
    Read c w t (power k) ((w.length+2)^k) ∧ Read c w t 0 (w.length+2) ∧
    Stores t (offset c (work k) w) (Multiply.cleared c w) ∧
    Stores t (offset c 3 w) (Multiply.cleared c w) := by
  obtain ⟨xs,ys,h,px,py⟩ := s.registers
  exact ⟨⟨xs,h.len,h.counter,px⟩,⟨ys,h.add.sourceWidth,h.add.source,py⟩,
    h.add.target,h.add.tmp⟩

theorem positions (k : Nat) :
    PreservingAdd.Positions 5 (power k) 3 (work k) 4 ∧
    PreservingAdd.Positions 5 0 3 (work k) 4 := by
  unfold power work ClockPower.slot
  cases ClockPower.odd k <;> constructor <;>
    exact ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩

def add (k j : Nat) := (PreservingAdd.program (4-j) 1 (4-work k)).runOn

theorem advance {M : Transducer n 1} {budget v j x : Nat}
    (s : Stage M c w t budget v) (ready : ClockPower.Ready c k w t)
    (pos : PreservingAdd.Positions 5 j 3 (work k) 4)
    (src : Read c w t j x) (fit : x+v < 2^widthAt c w) :
    Stage (M.chain (add k j)) c w t budget (x+v) := by
  obtain ⟨b,h,i,p,o,l,valid,frame,ys,ly,sy,vy⟩ := s.done
  obtain ⟨xs,lx,sx,vx⟩ := src
  have data : PreservingAdd.Triple c 5 j 3 (work k) w (M.run w b).tape xs ys
      (Multiply.cleared c w) :=
    ⟨⟨valid,lx,ly,frame.other pos.distinct pos.distinct lx sx,sy⟩,List.length_replicate,
      frame.other pos.tmpTarget pos.tmpTarget List.length_replicate (sources ready).2.2.1⟩
  obtain ⟨d,u,ds,halt,last,data',eq,away,out,peak⟩ :=
    PreservingAdd.chain_sum 0 pos data h i p rfl
  rw [vx,vy,Nat.mod_eq_of_lt fit] at eq
  refine ⟨d,halt,?_,?_,out.trans o,Nat.le_trans (Nat.le_of_eq peak) l,?_,?_,?_⟩
  all_goals unfold add; rw [last]
  · rfl
  · rfl
  · exact data'.valid
  · exact fun y a b => (away y a b).trans (frame y a b)
  · exact ⟨ds,data'.targetWidth,data'.target,eq⟩

end ATL.Complexity.HardAccumulator
