import ATL.Complexity.ATSReplayRawRun
import ATL.Complexity.ATSReplayLink

/-! Recover the finite replay input from the four exposed decoder stacks.
The equality with the old verifier covers every binary word. In particular
a missing mask, timeout or shortened certificate is not a promise violation. -/
namespace ATL.Complexity.ATSOracleTape

open Encoding ATSStack
variable {n a : Nat} (T : Table n a) (d : Nat)

def Raw.Packet.result (x : Raw.Packet) :=
  Frame.drive T (clock d x.word.length) (Frame.initial T x.word) x.prior

theorem verify_read (u : Word) :
    verify T d u = match Raw.read (d+1) u with
    | none => false
    | some x => (x.result T d).check x.cert := by
  rw [verify,Raw.read_eq]
  cases decode (d+1) u with
  | none => rfl
  | some h => exact (Frame.prefix_eq T (clock d) h.word h.answers h.index.val
      (Nat.le_of_lt h.index.isLt) h.cert).symm

theorem Raw.Packet.fuel_le {u : Word} {x : Raw.Packet}
    (h : Raw.read (d+1) u = some x) : clock d x.word.length ≤ u.length := by
  have := (Raw.fits h).1
  have e := Nat.pow_le_pow_right (show 0 < x.word.length+2 by omega) (show d ≤ d+1 by omega)
  unfold clock
  omega

namespace Engine

def sources : Track → Option Raw.Track
  | .right => some .word
  | .fuel => some .fuel
  | .prior => some .prior
  | .cert => some .cert
  | _ => none

def wiring := Program.mirror taps none sources

theorem align (s : Stacks Raw.Track Bool) (x : Raw.Packet)
    (w : s .word = x.word) (p : s .prior = x.prior) (z : s .cert = x.cert)
    (f : s .fuel = List.replicate ((x.word.length+2)^d) true) :
    (pair T).enter wiring (fun k => (s k).map .input) =
      entry x.word (clock d x.word.length) x.prior x.cert := by
  apply Program.enter_before (program T) sources
  simp only [Program.enter,program,loaded,pack]
  congr 1
  funext k
  cases k <;> simp [Program.route,sources,w,p,z,f,clock]

theorem charge_mono {t u : Nat} (h : t ≤ u) : charge t ≤ charge u := by
  have : (t+1)^2 ≤ (u+1)^2 := Nat.pow_le_pow_left (by omega) _
  unfold charge
  omega

end Engine
end ATL.Complexity.ATSOracleTape
