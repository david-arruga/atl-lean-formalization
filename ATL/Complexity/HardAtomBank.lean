import ATL.Complexity.HardAtomSpace

/-! The header writer can reserve room for the high marker as well.
Slot three is the only mutable field at arithmetic boundaries. -/
namespace ATL.Complexity.HardAtomBank
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := HardHeaderMachine.writer n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = HardHeader.bits n a k w.length ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 4 w ∧
        ClockPower.Ready c k w (T.run w d).tape ∧ T.space w d ≤ budget c w.length := by
  obtain ⟨c,all⟩ := ClockPower.stream_power (n+1) (a+1) k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,init⟩ := all w
  have room := Nat.lt_of_le_of_lt (reserve n a k w.length) cap
  have fit : 2*span k w.length < 2^widthAt c w := by unfold count at room; omega
  obtain ⟨t,ready,stage⟩ := load init fit
  obtain ⟨d,h,o,i,p,eq,b⟩ := HardHeader.restore n a ready stage
  exact ⟨room,d,h,o,i,p,eq.symm ▸ ready,b⟩

variable (s : ClockPower.Ready c k w t)
include s

theorem valid : Valid c 5 w t := by
  obtain ⟨_,_,data,_,_⟩ := s.registers
  exact data.add.valid

theorem frame (len : xs.length = W) :
    Transfer.Unchanged c 3 3 w t (layout L xs t) := by
  intro j away _
  exact Transfer.outside_write (sources s).2.2.2 (len.trans List.length_replicate.symm)
    (by rwa [Multiply.cleared,List.length_replicate])

theorem recover (len : xs.length = W) (stored : Stores u L xs)
    (same : Transfer.Unchanged c 3 3 w t u) : u = layout L xs t := by
  funext j
  by_cases out : Transfer.Outside L W j
  · exact (same j out out).trans (frame s len j out out).symm
  · exact PreservingAdd.agree_digits (stores_of_agreement _ _ _ t (fun _ _ _ => rfl))
      stored (by rwa [len])

theorem affine (i : Position w) {j x : Nat} (pos : PreservingAdd.Positions 5 j 3 (work k) 4)
    (src : Read c w t j x) (len : xs.length = W) (m z : Nat)
    (fit : value xs + m*x + z < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = value xs + m*x + z ∧
      StateCount.Run c i (StateCount.affine (4-j) 1 (4-work k) m z)
        (layout L xs t) (layout L ys t) f := by
  obtain ⟨ds,sz,addr,eq⟩ := src
  have F := frame s len
  have data : StateCount.Data c j 3 (work k) w (layout L xs t) ds xs :=
    ⟨⟨(valid s).replace ⟨3,by decide⟩ xs len,sz,len,
      F.other pos.distinct pos.distinct sz addr,stores_of_agreement _ _ _ t (fun _ _ _ => rfl)⟩,
      List.length_replicate,F.other pos.tmpTarget pos.tmpTarget List.length_replicate
        (sources s).2.2.1⟩
  obtain ⟨u,ys,f,run,d,v,G⟩ := StateCount.affine_run i pos data m z (by rwa [eq])
  rw [eq] at v
  rw [recover s d.targetWidth d.target (fun j h g => (G j h g).trans (F j h g))] at run
  exact ⟨ys,f,d.targetWidth,v,run⟩

end ATL.Complexity.HardAtomBank
