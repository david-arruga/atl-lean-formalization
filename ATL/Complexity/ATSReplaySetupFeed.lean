import ATL.Complexity.ATSReplaySetup
import ATL.Complexity.ATSReplayJoin
import ATL.Complexity.ATSReplayAlphabet
import ATL.Complexity.ATSStackWriterTransfer

/-! Feed the four prepared dimensions to an arbitrary downstream
program. Its alphabet can be larger than binary. Each input track
starts empty or receives a live mirror of a designated setup track.
Duplicating tracks incurs no unbounded copy at the phase change. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack
variable {Q K A : Type} (P : Program Q K A) (put : Bool → A) (get : A → Bool)
  (wire : K → Option Axis) (s k j : Nat)

def entry (w : Word) (p z H : Nat) :=
  P.enter wire (fun a => (values w p z H a).map put)

def source (wire : K → Option Axis) (i : K) := (wire i).map port

def feed :=
  ((program s k j).recode put get).join P (fun _ => true) (source wire)

theorem entry_eq (w : Word) :
    let r := (program s k j).run w ((w.length+2)^(degree s k j))
    P.enter (source wire) (r.recode put).stacks =
      entry P put wire w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j) := by
  simp only [Program.enter,entry,State.recode]
  congr 1
  funext i
  simp only [Program.route,source]
  cases wire i with
  | none => rfl
  | some a => simp only [Option.map_some,(prepared s k j w).2 a]

theorem feed_path (inv : Function.LeftInverse get put)
    (w : Word) (t : Nat) (y : ATSStack.State Q K A)
    (tail : P.Path
      (entry P put wire w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j)) t y) :
    let R := feed P put get wire s k j
    let r := (program s k j).run w ((w.length+2)^(degree s k j))
    R.Path (R.initial w) ((w.length+2)^(degree s k j)+1+t)
      (Program.after (Controls s k j) (r.recode put).stacks y) := by
  dsimp only [feed]
  rw [Program.join_initial]
  let i := (w.length+2)^(degree s k j)
  let r := (program s k j).run w i
  let L := (program s k j).recode put get
  have front : L.Path (L.initial w) i (r.recode put) :=
    ⟨i,Nat.le_refl _,by rw [Program.runFrom_initial]; exact Program.recode_run _ _ _ inv _ _⟩
  have exit : L.answer (r.recode put).control = some true := (prepared s k j w).1
  rw [← entry_eq P put wire s k j w] at tail
  exact Program.join_continue L P (fun _ => true) (source wire) front exit rfl tail

theorem feed_bound (N e d : Nat) :
    (N+2)^e+1+(N+2)^d ≤ (N+2)^(max e d+2) := by
  have u := Nat.pow_le_pow_right (show N+2 > 0 by omega) (show e ≤ max e d by omega)
  have v := Nat.pow_le_pow_right (show N+2 > 0 by omega) (show d ≤ max e d by omega)
  have t := Nat.mul_le_mul_left ((N+2)^(max e d))
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
  have p := Nat.pow_pos (n:=max e d) (show N+2 > 0 by omega)
  rw [Nat.pow_add (N+2) (max e d) 2]
  omega

end ATL.Complexity.ATSOracleTape.Setup
