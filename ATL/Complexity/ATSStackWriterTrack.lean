import ATL.Complexity.ATSStackWriterSend
import ATL.Complexity.ATSStackWriterSafe
import ATL.Complexity.ATSStackHalt

/-! Read any chosen stack from top to bottom at the first halt. This
also covers an immediate halt, where the source is still on the tape
in the ordinary binary input alphabet rather than the work alphabet. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A]
  (P : Program Q K A) (k : K) (bit : A → Bool)

def project (s : State Q K A) : List Bool := (s.stacks k).map bit

noncomputable def readout (y : Letter K A) : Option Bool := (P.unpack y k).map bit

/-- The selected track is printed regardless of the terminal polarity. -/
def PrintsWithin (f : List Bool → List Bool) (T : Nat → Nat) : Prop :=
  ∀ w, ∃ i ≤ T w.length, ∃ b, P.observe w i = some b ∧ project k bit (P.run w i) = f w

noncomputable def printer := Writer.writer P.compile (P.readout k bit)

variable {P} {w : List Bool} {t : Nat} {x : Int} {r : State Q K A} {l : Nat}

theorem Ready.segment (a : P.Ready w t x r l) (i : Nat) :
    P.readout k bit ((P.compile.run w t).tape ((P.compile.run w t).head+i)) =
      (project k bit r)[i]? := by
  rw [a.head,readout,project,List.getElem?_map]
  by_cases h : i < l
  · rw [a.valid i h]; rfl
  · rw [a.endblank i (by omega),
      List.getElem?_eq_none (Nat.le_trans (a.fits k) (Nat.le_of_not_gt h))]
    rfl

variable (P)

theorem exact_print {i : Nat} {b : Bool} (h : P.FirstHalt w i b) :
    let z := project k bit (P.run w i)
    let t := Writer.clock w.length (elapsed w.length i) z.length
    (P.printer k bit).FirstHalt w t ∧ (P.printer k bit).output w t = z := by
  have a := P.ready_before w i h.2
  exact Writer.first P.compile (P.readout k bit) (P.compile_first h)
    (fun j _ => P.nonnegative w j) (fun j _ => a.segment k bit j)

theorem print_length {i : Nat} {b : Bool} (h : P.FirstHalt w i b) :
    (project k bit (P.run w i)).length ≤ max w.length 1+i := by
  rw [project,List.length_map]
  exact (P.ready_before w i h.2).fits k

def printClock (n i : Nat) := Writer.clock n (elapsed n i) (max n 1+i)

theorem printWithin {f : List Bool → List Bool} {T : Nat → Nat}
    (h : P.PrintsWithin k bit f T) (w : List Bool) :
    ∃ t ≤ printClock w.length (T w.length), (P.printer k bit).FirstHalt w t ∧
      (P.printer k bit).output w t = f w := by
  obtain ⟨i,hi,b,e,eq⟩ := h w
  obtain ⟨j,hj,hb,st⟩ := P.reach w e
  have last := P.exact_print k bit hb
  refine ⟨_,?_,last.1,last.2.trans ?_⟩
  · have := P.print_length k bit hb
    have := elapsed_mono w.length (Nat.le_trans hj hi)
    unfold printClock Writer.clock
    omega
  · rw [st,eq]

theorem printClock_poly (n d : Nat) :
    printClock n ((n+2)^d) ≤ 12 * (n+2)^(d+(d+1)) := by
  have b : n+2 ≤ (n+2)^(d+(d+1)) := by
    simpa using Nat.pow_le_pow_right (n := n+2) (by omega)
      (show 1 ≤ d+(d+1) from by omega)
  have c : (n+2)^d ≤ (n+2)^(d+(d+1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have := elapsed_poly n d
  unfold printClock Writer.clock
  omega

end ATL.Complexity.ATSStack.Program
