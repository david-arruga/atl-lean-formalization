import ATL.Complexity.CounterFold

/-! Eager nested scans of the same menu shape. No product or rank
operation occurs in the control loop. The outcome lookup is still abstract. -/
namespace ATL.Complexity.CounterSearch
open Encoding MenuLayout MenuSweep MenuOrdinal CounterFold RankPredecessor RegionPass

variable {k : Nat} (d : Menus k) (c : Fin k → Bool) (target : Nat → Bool) (fuel : Nat)

def replies (ds : Digits) :=
  scan (· && ·) true (fun es n => !DigitAgreement.check (DigitAgreement.mask c) ds es || target n)
    fuel (fresh d) 0

def candidates :=
  scan (· || ·) false (fun ds _ => (replies d c target fuel ds).1) fuel (fresh d) 0

theorem inner (enough : entries d ≤ fuel) {ds : Digits} (h : Ready d ds) :
    replies d c target fuel ds = (wins d c target (value ds),fresh d) := by
  unfold replies wins
  rw [← CounterFold.all]
  exact complete _ _ _ _ (fun es g => by rw [DigitAgreement.correct c h g]) fuel enough

theorem outer (enough : entries d ≤ fuel) :
    candidates d c target fuel = (search d c target,fresh d) := by
  unfold candidates search
  rw [← CounterFold.any]
  exact complete _ _ _ _ (fun ds h => by rw [inner d c target fuel enough h]) fuel enough

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Mask" => Vector Bool x.players.val

def test (w : Word) (s : Fin Q) (mask : Mask) (r : Report Q) :=
  candidates (x.rows s).menus (fun i => mask[i.val]) (hit x w s r) w.length

theorem correct {w : Word} (h : decodeGame w = some x) (s : Fin Q) (mask : Mask) (r : Report Q) :
    test x w s mask r = (atS (RegionPass.next x mask r) s,fresh (x.rows s).menus) := by
  rw [test,outer _ _ _ _ (Nat.le_trans (GameBounds.local_entries x s)
    (GameBounds.decoded h).transitions),← RankPredecessor.bit x h]
  rfl

end ATL.Complexity.CounterSearch
