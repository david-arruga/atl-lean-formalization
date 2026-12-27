import ATL.Complexity.ATSAdaptiveLeaf
import ATL.Complexity.ATSReplayPacket

/-! The oracle verifier sees exactly the current query and the supplied
certificate. Every track in the new control is a fixed mirror or is blank.
Previous answers may be arbitrary, including negative answers. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSStack
variable {n a m c : Nat} (T : Table n a) (M : Machine m c) (k : Nat)

def leaf (a : Nat) :=
  (inspector M k).recode (Symbol.input (extra:=a)) Engine.bit

def feed : Witness.Track → Option Engine.Track := fun j =>
  match Witness.source j with
  | none => none
  | some false => some .query
  | some true => some .cert

def taps (c : Nat) := Program.mirror (decoderWire (c:=c)) none feed

def pair := (Engine.program T).join (leaf M k a) Engine.forward (taps c)

def entry (n a m c k : Nat) (w : Word) (t : Nat) (prior z : Word) :=
  Program.before (Witness.Control k ⊕ Ordinary.Control m c) (taps c)
    (Engine.loaded (n:=n) (a:=a) w t prior z)

theorem load_leaf (s : Stacks Engine.Track (Symbol a)) {q z : Word}
    (hq : s .query = q.map .input) (hz : s .cert = z.map .input) :
    (leaf M k a).enter (taps c) s = (startAt m c k q z).recode (Symbol.input (extra:=a)) := by
  simp only [Program.enter,leaf,inspector,Program.recode,Program.join,startAt,
    ATSStack.State.recode,Program.before,Witness.entry]
  congr 1
  funext j
  cases j with
  | inl v =>
    simp only [taps,Program.mirror,Program.route,Sum.elim_inl,feed]
    cases Witness.source v with
    | none => rfl
    | some b => cases b <;> first | exact hq | exact hz
  | inr v =>
    simp only [taps,Program.mirror,Program.route,Sum.elim_inr]
    cases decoderWire v with
    | none => rfl
    | some j =>
      simp only [Option.map_some,Option.getD_some,feed]
      cases Witness.source j with
      | none => rfl
      | some b => cases b <;> first | exact hq | exact hz

variable {V : Language} {e : Nat} (dec : M.DecidesWithin V (fun n => (n+2)^e))
include dec

theorem leaf_path (s : Stacks Engine.Track (Symbol a)) {q z : Word}
    (hq : s .query = q.map .input) (hz : s .cert = z.map .input) :
    ∃ x, (leaf M k a).Path ((leaf M k a).enter (taps c) s)
      ((q.length+z.length+2)^degree e k) x ∧
      (leaf M k a).answer x.control = some (check M e k q z) := by
  obtain ⟨x,⟨t,l,r⟩,answer⟩ := inspect M k dec q z
  subst x
  rw [load_leaf M k s hq hz]
  exact ⟨_,⟨t,l,Program.recode_runFrom _ Engine.bit _ (fun _ => rfl) _ _⟩,answer⟩

end ATL.Complexity.ATSOracleTape.Adaptive
