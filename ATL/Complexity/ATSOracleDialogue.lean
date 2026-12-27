import ATL.Complexity.ATSOracleBoundary
import ATL.Complexity.ATSMachineTransfer

/-! MC-011 candidate. Deliver the query sequence of a clocked
finite control to the abstract controller reduction. The next
reply verifier and the physical writer are explicit premises. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a) (O : Word → Bool)

theorem reached_run (budget : Nat → Nat) (w : Word) (b : Bool) (i j : Nat)
    (e : reached T O b i ((controller T budget).poll
      (ATSDialogue.run (controller T budget) O w j))) :
    (controller T budget).poll (ATSDialogue.run (controller T budget) O w (j+i)) =
      .halt b := by
  induction i generalizing j with
  | zero => exact e
  | succ i ih =>
    rw [reached.eq_def] at e
    rw [show j+(i+1)=j.succ+i by omega]
    apply ih
    simp only [ATSDialogue.run,advance,respond]
    cases t : (controller T budget).poll (ATSDialogue.run (controller T budget) O w j) with
    | halt => rw [t] at e; exact False.elim e
    | ask q f =>
      rw [t] at e
      exact e

theorem deliver (budget : Nat → Nat) (w : Word) :
    ∃ i ≤ budget w.length, (controller T budget).poll
      (ATSDialogue.run (controller T budget) O w i) =
        .halt ((observe T O w (budget w.length)).getD false) := by
  obtain ⟨i,l,e⟩ := reaches T O (budget w.length) (start T w)
  have f := tail_run T O w (budget w.length) 0
  rw [run,Nat.zero_add] at f
  rw [f] at e
  have t := reached_run T O budget w _ i 0 e
  rw [Nat.zero_add] at t
  exact ⟨i,l,t⟩

def clock (d N : Nat) := (N+2)^d

def DecidesWithin (L : Language) (d : Nat) :=
  ∀ w : Word, ∃ b, observe T O w (clock d w.length) = some b ∧ (b = true ↔ L w)

variable {L V : Language} {d k : Nat}

theorem decides (h : DecidesWithin T O L d) :
    ATSDialogue.Decides (controller T (clock d)) O L (d+1) := by
  intro w
  obtain ⟨b,t,ok⟩ := h w
  obtain ⟨i,l,e⟩ := deliver T O (clock d) w
  rw [t] at e
  refine ⟨i,?_,b,e,ok⟩
  have p := Nat.pow_pos (n:=d) (show 0 < w.length+2 by omega)
  unfold clock at l
  rw [Nat.pow_succ,Nat.mul_add]
  omega

theorem reduction (h : DecidesWithin T O L d)
    (c : Checks (controller T (clock d)) O V (d+1) k) (v : InP V)
    (writer : ATSMachineTransfer.SequentialWriter) :
    HardWriter.Reduces L ATSOnWords.Holds :=
  ATSMachineTransfer.dialogue _ _ (decides T O h) c v writer

end ATL.Complexity.ATSOracleTape
