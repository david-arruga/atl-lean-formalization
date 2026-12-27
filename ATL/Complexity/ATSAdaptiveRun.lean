import ATL.Complexity.ATSAdaptiveBridge
import ATL.Complexity.ATSReplayTotal

/-! A machine that checks just the current reply of a controller with
an arbitrary bounded-projection oracle. The reader and replay engine
have the same transition tables as the specialized SAT verifier. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSStack
variable {n a m c : Nat} (T : Table n a) (d : Nat) (M : Machine m c) (e k : Nat)

def confirm (z : Word) : Result → Bool
  | .done b => b
  | .test q => check M e k q z

def verify (u : Word) : Bool :=
  match Raw.read (d+1) u with
  | none => false
  | some x => confirm M e k x.cert (x.result T d)

def language : Language := fun u => verify T d M e k u = true

def wire (c : Nat) := Program.mirror (taps c) none Engine.sources

def link (j : Engine.Track ⊕ Witness.Track ⊕ Ordinary.Track c) : Option (Option Raw.Track) :=
  (wire c j).map some

def program := (Pipeline.reader a d).join (pair T M k) (fun _ => true) link

theorem input {s : Stacks (Option Raw.Track) Bool} {x : Raw.Packet}
    (w : s (some .word) = x.word) (p : s (some .prior) = x.prior)
    (z : s (some .cert) = x.cert)
    (f : s (some .fuel) = List.replicate ((x.word.length+2)^d) true) :
    (pair T M k).enter link (fun k => (s k).map .input) =
      entry n a m c k x.word (clock d x.word.length) x.prior x.cert := by
  have a₀ : (Engine.program T).enter Engine.sources (fun j => (s (some j)).map .input) =
      Engine.loaded x.word (clock d x.word.length) x.prior x.cert := by
    simp only [Program.enter,Engine.program,Engine.loaded,Engine.pack]
    congr 1
    funext j
    cases j <;> simp [Engine.sources,Program.route,w,p,z,f,clock]
  have h := Program.enter_before _ _ _ (leaf M k a) Engine.forward (taps c) _ a₀
  unfold entry
  rw [← h]
  unfold Program.enter
  congr 1
  funext j
  simp only [Program.route,link,wire]
  cases Program.mirror (taps c) none Engine.sources j <;> rfl

variable {V : Language} (dec : M.DecidesWithin V (fun n => (n+2)^e))
include dec

theorem runs (w : Word) (t : Nat) (prior z : Word) :
    ∃ x, (pair T M k).Path (entry n a m c k w t prior z)
      (2*t+3+(t+z.length+2)^degree e k) x ∧
      (pair T M k).answer x.control =
        some (confirm M e k z (Frame.drive T t (Frame.initial T w) prior)) := by
  obtain ⟨y,h,g⟩ := Engine.runs T w t prior z
  cases eq : Frame.drive T t (Frame.initial T w) prior with
  | done b =>
    rw [eq] at g
    change y.control = _ at g
    refine ⟨_,((Engine.program T).join_path (leaf M k a) Engine.forward (taps c) h).mono
      (by omega),?_⟩
    change Program.stopOrPass Engine.forward y.control (Engine.answer y.control) = _
    rw [g]
    cases b <;> rfl
  | test q =>
    rw [eq] at g
    obtain ⟨endq,hq,hz⟩ := g
    obtain ⟨x,path,ok⟩ := leaf_path M k dec _ hq hz
    have le := Frame.query_size T eq
    simp only [Frame.initial,List.length_nil,Nat.zero_add] at le
    have v := (Engine.program T).join_continue (leaf M k a) Engine.forward (taps c)
      h (by rw [endq]; rfl) (by rw [endq]; rfl) path
    exact ⟨_,v.mono (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)),ok⟩

end ATL.Complexity.ATSOracleTape.Adaptive
