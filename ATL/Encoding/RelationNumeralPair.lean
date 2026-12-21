import ATL.Encoding.RelationNumeralGame

namespace ATL.Encoding.Listed.Relation.VM.Numeral
open Forward Validation

abbrev UnitRun := Local.System PC
abbrev Pair := UnitRun × UnitRun

def bank := Driver.localTape prog
def both : Driver Pair :=
  ⟨fun s => (bank.tick s.1,bank.tick s.2),fun s => bank.stopped s.1 && bank.stopped s.2⟩

def launch (s : Initial.Side) : Pair :=
  (input s.point s.width,input s.dest s.copy)

def output (x : Source) : Pair :=
  let v := Consumer.image x
  (Local.install (ready [v.start]),Local.install (ready (tape v)))

def ticks (x : Source) :=
  let v := Consumer.image x
  max (2*time [v.start]) (2*time (tape v))

theorem firstPair (x : Source) : both.First (launch (side x)) (ticks x) (output x) :=
  Driver.sync (startPoint x) (startDest x)
    (Driver.localStable _ _ (startPoint x).stop) (Driver.localStable _ _ (startDest x).stop)
    both Prod.mk (fun _ _ => rfl) (fun _ _ => rfl)

theorem stable (x : Source) : both.tick (output x) = output x := rfl

theorem pairBound (x : Source) (ok : x.Valid) (N : Nat)
    (h : 2*Wire.Pull.Project.Model.time x ≤ N) : ticks x ≤ 2*budget N := by
  obtain ⟨a,b⟩ := gameBound (Consumer.image x) N (Nat.le_trans (Unpack.emitted x ok) (by omega))
  exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left 2 a,Nat.mul_le_mul_left 2 b⟩

end ATL.Encoding.Listed.Relation.VM.Numeral
