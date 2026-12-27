import ATL.Complexity.ATSReplayLinear
import ATL.Complexity.ATSReplayPacket

/-! Composition of the timed raw reader, tape replay and SAT verifier.
The degree only affects the finite control. All inputs are charged,
including malformed packets with immoderately large advertised masks. -/
namespace ATL.Complexity.ATSOracleTape.Pipeline
open Encoding ATSStack
variable {n a : Nat} (T : Table n a) (d : Nat)

def reader (a d : Nat) :=
  (Raw.program d).limit.recode (Symbol.input (extra:=a)) Engine.bit

def link (k : Engine.Track ⊕ ATSReplaySAT.K) : Option (Option Raw.Track) :=
  (Engine.wiring k).map some

def program := (reader a d).join (Engine.pair T) (fun _ => true) link

theorem input {s : Stacks (Option Raw.Track) Bool} {x : Raw.Packet}
    (w : s (some .word) = x.word) (p : s (some .prior) = x.prior)
    (z : s (some .cert) = x.cert)
    (f : s (some .fuel) = List.replicate ((x.word.length+2)^d) true) :
    (Engine.pair T).enter link (fun k => (s k).map .input) =
      Engine.entry x.word (clock d x.word.length) x.prior x.cert := by
  rw [← Engine.align T d (fun k => s (some k)) x w p z f]
  unfold Program.enter
  congr 1
  funext k
  simp only [Program.route,link]
  cases Engine.wiring k <;> rfl

def bound (N : Nat) := 17*(N+1)+1+Engine.charge N

theorem total (u : Word) :
    ∃ x, (program T d).Path ((program T d).initial u) (bound u.length) x ∧
      (program T d).answer x.control = some (verify T d u) := by
  obtain ⟨y,⟨t,l,r⟩,h⟩ := Raw.linear d u
  let v := y.recode (Symbol.input (extra:=a))
  have p : (reader a d).Path ((reader a d).initial u) (17*(u.length+1)) v := by
    refine ⟨t,l,?_⟩
    rw [reader,Program.recode_initial,Program.recode_runFrom _ _ _ (fun _ => rfl),r]
  rw [verify_read,program,Program.join_initial]
  cases e : Raw.read (d+1) u with
  | none =>
    rw [e] at h
    have q : (reader a d).answer v.control = some false := h
    refine ⟨_,((reader a d).join_path (Engine.pair T) (fun _ => true) link p).mono
        (by unfold bound; omega),?_⟩
    change Program.stopOrPass (fun _ => true) v.control ((reader a d).answer v.control) = _
    rw [q]
    rfl
  | some x =>
    rw [e] at h
    obtain ⟨yes,w,i,z,f⟩ := h
    obtain ⟨b,k,ok⟩ := Engine.join_runs T x.word (clock d x.word.length) x.prior x.cert
    rw [← input T d w i z f] at k
    have le := Engine.charge_mono (Raw.Packet.fuel_le d e)
    have path := (reader a d).join_continue (Engine.pair T) (fun _ => true) link
      p (show (reader a d).answer v.control = some true from yes) rfl k
    exact ⟨_,path.mono (by unfold bound; omega),ok⟩

theorem quadratic (N : Nat) : bound N ≤ 85*(N+1)^2 := by
  have : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by decide) _
  unfold bound Engine.charge
  omega

theorem stack_decider :
    (program T d).DecidesWithin (language T d) (fun N => 85*(N+1)^2) := by
  intro u
  obtain ⟨x,⟨t,le,e⟩,h⟩ := total T d u
  rw [Program.runFrom_initial] at e
  exact ⟨t,Nat.le_trans le (quadratic u.length),verify T d u,by rw [Program.observe,e,h],Iff.rfl⟩

end ATL.Complexity.ATSOracleTape.Pipeline
