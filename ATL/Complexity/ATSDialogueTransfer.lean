import ATL.Complexity.ATSDialogue

/-! MC-011. Transfer from a deterministic adaptive controller.
The hypothesis Checks is on *all hypothetical prefixes*, with
a single ordinary polynomial-time verifier for every input and
round. Its job is to verify the current reply after replay. No
assumption is made that the controller can check the earlier bits.
An oracle machine simulation is a separate obligation. -/
namespace ATL.Complexity.ATSDialogue
open Encoding ATSSequential

variable {S : Type} (C : Controller S) (O : Word → Bool)

/-- Reserve one last slot for the output itself. -/
def Decides (L : Language) (s : Nat) :=
  ∀ w : Word, ∃ i < (w.length+2)^s, ∃ b,
    C.poll (run C O w i) = .halt b ∧ (b = true ↔ L w)

/-- For a current query, the existentially checked bit is its
oracle answer. For a terminal state, it is the controller's bit. -/
def Checks (V : Language) (s k : Nat) :=
  ∀ (w : Word) (a : Fin ((w.length+2)^s) → Bool) (r : Fin ((w.length+2)^s)),
    respond C O (replay C w a r.val) = true ↔
      ∃ z : Word, z.length = (w.length+2)^k ∧ V (input w a r z)

variable {s k : Nat} {L V : Language}

theorem consistent (check : Checks C O V s k) (w : Word) :
    ATSSequential.Consistent V w ((w.length+2)^k) (stream C O w ((w.length+2)^s)) := by
  intro r
  have t := check w (stream C O w ((w.length+2)^s)) r
  rw [replay_eq C O _ _ _ (Nat.le_of_lt r.isLt)] at t
  exact t

theorem projection_iff (d : Decides C O L s) (c : Checks C O V s k) (w : Word) :
    L w ↔ projection V s k w := by
  obtain ⟨i,hi,b,h,a⟩ := d w
  have pos : 0 < (w.length+2)^s := Nat.pow_pos (by omega)
  rw [projection,final_iff pos (consistent C O c w),final C O pos hi h]
  exact a.symm

theorem verified (d : Decides C O L s) (c : Checks C O V s k) (v : InP V) :
    Verifiable L := ⟨V,s,k,v,projection_iff C O d c⟩

theorem transfer (d : Decides C O L s) (c : Checks C O V s k) (v : InP V) :
    ∃ (n a : Nat) (M : Machine n a) (j r : Nat), ∀ w : Word,
      let t := write M s k j w
      ATSSNSAT.Input.Legal t.out ∧ (ATSOnWords.Holds t.out ↔ L w) ∧
        t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r := by
  obtain ⟨i,n,a,M,dec⟩ := v
  let j := exponent s k i
  refine ⟨n,a,M,j,coefficient n a s k j + j*16,fun w => ?_⟩
  obtain ⟨ok,e,b,f⟩ := project M dec s k w
  exact ⟨ok,e.trans (projection_iff C O d c w).symm,b,Nat.le_trans f (absorb_coefficient ..)⟩

end ATL.Complexity.ATSDialogue
