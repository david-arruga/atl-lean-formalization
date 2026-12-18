import ATL.Complexity.HardFirstMachine
import ATL.Complexity.RootLoop

/-! A live counter in slot four supplies the variable part of an atom.
The input cursor is arbitrary. Marker five is the new home. -/
namespace ATL.Complexity.HardLiveAtom
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w

structure Bank (c k : Nat) (w : Word) (t : Tape) (j : Nat) : Prop where
  ready : ClockPower.Ready c k w t
  valid : Valid c 6 w t
  index : Read c w t 4 j

def addIndex (k : Nat) := StateCount.affine 1 2 (5-work k) 1 0

def field (n a k m : Nat) :=
  Control.branch (HardAtom.prep n a k m 0).farther (fun _ =>
    Control.branch (addIndex k) (fun _ => LiveTarget.scanner.farther))

def program (n a k m : Nat) :=
  HardAtomPrint.seq (literal [false,false,false]) (field n a k m)

variable (s : Bank c k w t j) (i : Position w)
include s

theorem addition (len : xs.length = W) (fit : value xs + j < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = value xs + j ∧
      Exec i (offset c 0 w) A (addIndex k) (layout L xs t) (layout L ys t) f := by
  obtain ⟨ds,sz,addr,eq⟩ := s.index
  have ht := (positions k).2.tmpLeft
  have p : PreservingAdd.Positions 6 4 3 (work k) 5 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by omega,(positions k).2.tmpTarget,by omega⟩
  have F := HardAtomBank.frame s.ready len
  have data : PreservingAdd.Triple c 6 4 3 (work k) w
      (layout L xs t) ds xs (Multiply.cleared c w) :=
    ⟨⟨s.valid.replace ⟨3,by decide⟩ xs len,sz,len,
      F.other p.distinct p.distinct sz addr,stores_of_agreement _ _ _ t (fun _ _ _ => rfl)⟩,
      List.length_replicate,F.other p.tmpTarget p.tmpTarget List.length_replicate
        (sources s.ready).2.2.1⟩
  obtain ⟨u,ys,f,run,d,v,G⟩ := StateCount.affine_at i p data 1 0 (by simpa [eq] using fit)
  rw [HardAtomBank.recover s.ready d.targetWidth d.target
    (fun x h g => (G x h g).trans (F x h g))] at run
  exact ⟨ys,f,d.targetWidth,by simpa [eq] using v,run⟩

variable (room : Room n a k c w)
include room

theorem run (m : Nat) (v : Fin P) (eq : v.val = m*D+j) :
    Call i A (program n a k m) t t true (HardAtom.bits v) := by
  have fit := marked room v
  rw [PaddedIndex.marked,eq] at fit
  obtain ⟨ds,f,len,val,one⟩ := HardAtom.prepared s.ready room i m 0 (by omega)
  obtain ⟨ys,g,sz,y,two⟩ := addition s i len (by omega)
  have last := HardAtomPrint.scan i v s.ready sz (by rw [PaddedIndex.marked,eq]; omega)
  have home := s.valid.neighbours 4 (by decide)
  have left := farther home ((s.valid.replace ⟨3,by decide⟩ ds len).neighbours 4
    (by decide)) (quiet one)
  have right := farther ((s.valid.replace ⟨3,by decide⟩ ys sz).neighbours 4
    (by decide)) home last
  exact seq_run (literal_run i A t [false,false,false])
    (branch (fun _ => Control.branch (addIndex k) (fun _ => LiveTarget.scanner.farther))
      left (branch (fun _ => LiveTarget.scanner.farther) (quiet two) right))

theorem time_run (lt : j < D) :
    Call i A (program n a k 0) t t true (HardAtom.bits ((N).time j)) :=
  run s i room _ _ (by rw [time n a _ _ lt,Nat.zero_mul,Nat.zero_add])

theorem place_run (lt : j < D+2) :
    Call i A (program n a k 1) t t true (HardAtom.bits ((N).place j)) :=
  run s i room _ _ (by rw [place n a _ _ lt,Nat.one_mul])

end ATL.Complexity.HardLiveAtom
