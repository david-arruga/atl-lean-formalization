import ATL.Complexity.ImplicitRoundVerifier

/-! Every adaptive two-block oracle machine has a single ordinary polynomial verifier for all rounds. Histories use only the earlier bits. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

open ATSOracleTape ATSOracleTape.Adaptive ATSVerifier ATSDialogue

variable {p : Nat}

def Consistent (V : Language) (w : Word) (k : Nat) (a : Fin p → Bool) :=
  ∀ r, a r = true ↔ Cells.Both k (fun x y => V (ATSSequential.input w a r (x ++ y)))

theorem unique {V : Language} {w : Word} {k : Nat} {a b : Fin p → Bool}
    (f : Consistent V w k a) (g : Consistent V w k b) : a = b := by
  have u : ∀ i, ∀ r : Fin p, r.val < i → a r = b r := by
    intro i
    induction i with
    | zero => intro r h; omega
    | succ i ih =>
      intro r hr
      have e : ∀ t : Fin p, t.val < r.val → a t = b t := fun t h => ih t (by omega)
      apply Bool.eq_iff_iff.mpr
      rw [f r,g r]
      simp only [ATSSequential.input_eq w _ r e]
  exact funext fun r => u p r r.isLt

def Represents (V : Language) (s k : Nat) (L : Language) :=
  ∀ w : Word, let p := (w.length+2)^s
    ∃ a : Fin p → Bool, Consistent V w ((w.length+2)^k) a ∧
      (a ⟨p-1,by have : 0 < p := Nat.pow_pos (by omega); omega⟩ = true ↔ L w)

theorem sequential {L : Language} (h : InDelta3P L) :
    ∃ V s k, InP V ∧ Represents V s k L := by
  obtain ⟨O,⟨V,s,j,p,spec⟩,n,a,d,T,runT⟩ := h
  let k := exponent d s j
  obtain ⟨B,hB,g⟩ := realizer T d k p s j
  let C := controller T (ATSOracleTape.clock d)
  refine ⟨B,d+1,k,hB,fun w => ?_⟩
  let b := stream C O w ((w.length+2)^(d+1))
  refine ⟨b,fun r => ?_,?_⟩
  · have t := reply T d O w b r
    rw [replay_eq C O _ _ _ (Nat.le_of_lt r.isLt)] at t
    change respond C O (run C O w r.val) = true ↔ _
    rw [t]
    apply (projected spec d w.length (question T d w b r) (fun _ => small T d w b r)).trans
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    exact forall_congr' fun y => forall_congr' fun _ => (g ⟨w,b,r,x,y,hx⟩).symm
  · obtain ⟨i,l,u,t,f⟩ := ATSOracleTape.decides T O runT w
    exact (iff_of_eq (congrArg (· = true) (final C O (Nat.pow_pos (by omega)) l t))).trans f

end ATL.Complexity.Implicit.Sequential
