import ATL.Complexity.ATSAdaptiveRun
import ATL.Complexity.ATSStackSimulation

/-! A total polynomial clock for the generic reply verifier. The length of
the current query plus the certificate fits in the original packet. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSStack
variable {n a m c : Nat} (T : Table n a) (d : Nat) (M : Machine m c) (e k : Nat)

def bill (N : Nat) := 17*(N+1)+1+(2*N+3+(N+2)^degree e k)

theorem power (N : Nat) : bill e k N ≤ (N+2)^(degree e k+5) := by
  have h : N+2 ≤ (N+2)^degree e k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < N+2 by omega)
      (show 1 ≤ degree e k by unfold degree; omega)
  have := Nat.mul_le_mul_left ((N+2)^degree e k)
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 5)
  rw [bill,Nat.pow_add]
  omega

theorem room {u : Word} {x : Raw.Packet} (h : Raw.read (d+1) u = some x) :
    clock d x.word.length + x.cert.length ≤ u.length := by
  have := (Raw.fits h).1
  have p := Nat.pow_le_pow_right (show 0 < x.word.length+2 by omega)
    (show d ≤ d+1 by omega)
  unfold clock
  omega

variable {V : Language} (dec : M.DecidesWithin V (fun n => (n+2)^e))
include dec

theorem total (u : Word) :
    ∃ x, (program T d M k).Path ((program T d M k).initial u) (bill e k u.length) x ∧
      (program T d M k).answer x.control = some (verify T d M e k u) := by
  obtain ⟨y,⟨t,l,r⟩,h⟩ := Raw.linear d u
  let v := y.recode (Symbol.input (extra:=a))
  have p : (Pipeline.reader a d).Path ((Pipeline.reader a d).initial u) (17*(u.length+1)) v := by
    refine ⟨t,l,?_⟩
    rw [Pipeline.reader,Program.recode_initial,Program.recode_runFrom _ _ _ (fun _ => rfl),r]
  rw [verify,program,Program.join_initial]
  cases a₁ : Raw.read (d+1) u with
  | none =>
    rw [a₁] at h
    have q : (Pipeline.reader a d).answer v.control = some false := h
    refine ⟨_,((Pipeline.reader a d).join_path (pair T M k) (fun _ => true) link p).mono
        (by unfold bill; omega),?_⟩
    change Program.stopOrPass (fun _ => true) v.control ((Pipeline.reader a d).answer v.control) = _
    rw [q]
    rfl
  | some x =>
    rw [a₁] at h
    obtain ⟨yes,w,i,z,f⟩ := h
    obtain ⟨b,t₁,ok⟩ := runs T M e k dec x.word (clock d x.word.length) x.prior x.cert
    rw [← input T d M k w i z f] at t₁
    have le := room d a₁
    have path := (Pipeline.reader a d).join_continue (pair T M k) (fun _ => true) link
      p (show (Pipeline.reader a d).answer v.control = some true from yes) rfl t₁
    exact ⟨_,path.mono (Nat.add_le_add (Nat.le_refl _)
      (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _))),ok⟩

theorem stack_decider :
    (program T d M k).DecidesWithin (language T d M e k) (fun N => (N+2)^(degree e k+5)) := by
  intro u
  obtain ⟨x,⟨t,le,h⟩,f⟩ := total T d M e k dec u
  rw [Program.runFrom_initial] at h
  exact ⟨t,Nat.le_trans le (power e k u.length),verify T d M e k u,
    by rw [Program.observe,h,f],Iff.rfl⟩

theorem polynomial : InP (language T d M e k) :=
  (program T d M k).inP _ (stack_decider T d M e k dec)

end ATL.Complexity.ATSOracleTape.Adaptive
