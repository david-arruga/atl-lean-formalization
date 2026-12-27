import ATL.Complexity.ATSStackReturn

/-! Exact costs and observation at every simulated time. The compiler
uses a single control table for all words. A halted state is preserved
by the physical machine, so later deadlines still give its bit. -/
namespace ATL.Complexity.ATSStack.Program
open Listing
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A] {P : Program Q K A}
  {w : List Bool} {t : Nat} {x : Int} {r : State Q K A} {l : Nat}

theorem Ready.advance (h : P.Ready w t x r l) (live : P.answer r.control = none) :
    P.Ready w (t + (2*l+3)) (x+1) (P.tick r) (l+1) := by
  obtain ⟨q,es,cmd⟩ : ∃ q es, P.instruction r.control (tops r.stacks) = (q,es) :=
    ⟨_,_,rfl⟩
  cases l with
  | zero => have := h.pos; omega
  | succ i =>
    have a := (h.sweep live cmd (Nat.lt_succ_self i)).turn h.fits
    have b := (a.walk (Nat.le_succ _)).finish (by omega) (h.fits.edit es)
    rw [tick,live]
    simp only [cmd]
    rw [show t + (2*i.succ+3) = t+1+i+2+(i+1)+1 from by omega]
    exact b

theorem Ready.observe (h : P.Ready w t x r l) : P.compile.observe w t = P.answer r.control := by
  rw [Machine.observe,h.control]
  change P.out (read (code _)) = _
  rw [read_code]; rfl

/-- Elapsed time at the boundary of slot i. The first sweep takes
2·max(n,1)+3 steps, and each further sweep takes two more. -/
def elapsed (n i : Nat) := i * (2 * max n 1 + i + 2)

theorem elapsed_succ (n i : Nat) :
    elapsed n (i+1) = elapsed n i + (2 * (max n 1+i) + 3) := by
  unfold elapsed
  rw [Nat.succ_mul,show 2*max n 1 + (i+1) + 2 = (2*max n 1 + i + 2)+1 from by omega,
    Nat.mul_succ]
  omega

theorem elapsed_mono (n : Nat) {i j : Nat} (h : i ≤ j) : elapsed n i ≤ elapsed n j :=
  Nat.mul_le_mul h (by omega)

variable (P)

theorem boundary (w : List Bool) (i : Nat) :
    P.Ready w (elapsed w.length i) (i : Int) (P.run w i) (max w.length 1+i) ∨
    ∃ b, P.observe w i = some b ∧ P.compile.observe w (elapsed w.length i) = some b := by
  induction i with
  | zero => left; simpa [elapsed,run] using P.initial_ready w
  | succ i ih =>
    cases a : P.observe w i with
    | none =>
      rcases ih with h|⟨b,e,_⟩
      · left
        rw [elapsed_succ,run,Int.natCast_succ]
        exact h.advance a
      · rw [e] at a; contradiction
    | some b =>
      right
      have g : P.compile.observe w (elapsed w.length i) = some b := by
        rcases ih with h|⟨c,e,m⟩
        · rw [h.observe]; exact a
        · rw [← e] at m; exact m.trans a
      refine ⟨b,?_,P.compile.persists g (elapsed_mono _ (Nat.le_succ _))⟩
      unfold observe at a
      rw [observe,run,tick,a]
      exact a

theorem compile_observe (w : List Bool) (i : Nat) :
    P.compile.observe w (elapsed w.length i) = P.observe w i := by
  rcases P.boundary w i with h|⟨b,e,m⟩
  · exact h.observe
  · exact m.trans e.symm

theorem compile_decides {L : Language} {T : Nat → Nat} (h : P.DecidesWithin L T) :
    P.compile.DecidesWithin L (fun n => elapsed n (T n)) := by
  intro w
  obtain ⟨i,hi,b,a,e⟩ := h w
  have g := (P.compile_observe w i).trans a
  obtain ⟨t,ht,first⟩ := (P.compile.observe_iff ..).mp g
  exact ⟨t,Nat.le_trans ht (elapsed_mono _ hi),b,first,e⟩

theorem dtime {L : Language} {T : Nat → Nat} (h : P.DecidesWithin L T) :
    DTime (fun n => elapsed n (T n)) L :=
  ⟨_,_,P.compile,P.compile_decides h⟩

theorem elapsed_poly (n d : Nat) : elapsed n ((n+2)^d) ≤ 5 * (n+2)^(d+(d+1)) := by
  have b : n+2 ≤ (n+2)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := n+2) (by omega) (show 1 ≤ d+1 from by omega)
  have c : (n+2)^d ≤ (n+2)^(d+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  rw [elapsed,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm 5,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Polynomial-time stack programs decide languages in the project's
ordinary deterministic one-tape class, with the original input layout
and an actual first halt on every word. -/
theorem inP {L : Language} (d : Nat) (h : P.DecidesWithin L (fun n => (n+2)^d)) :
    InP L :=
  InP.of_bound (P.dtime h) 5 (d+(d+1)) (fun n => elapsed_poly n d)

end ATL.Complexity.ATSStack.Program
