import ATL.Complexity.ATSVerifierFamilyGame

/-! Bounded existential projections of the project's binary InP
languages, with no restriction on the empty certificate and no
padding closure assumption. Only the indexed writer is priced. -/
namespace ATL.Complexity.ATSVerifier.Family.Bounded
open Encoding ATSClauses ATSOnWords
variable {n a : Nat} {M : Machine n a} {V : Language} {d : Nat}

def projection (V : Language) (k : Nat) : Language :=
  fun w => ∃ z : Word, z.length ≤ (w.length+2)^k ∧ V (pair w z)

theorem language_iff (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (k : Nat) (w : Word) :
    language M k (exponent k d) w ↔ projection V k w := by
  constructor
  · rintro ⟨z,l,h⟩
    exact ⟨z,l,(dec.accepts _ (clock k d w z l)).mp h⟩
  · rintro ⟨z,l,h⟩
    exact ⟨z,l,(dec.accepts _ (clock k d w z l)).mpr h⟩

theorem project (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (k : Nat) (w : Word) :
    let j := exponent k d
    let t := write M k j w
    Promised t.out ∧ (Pre t.out ↔ projection V k w) ∧ (Holds t.out ↔ projection V k w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ coefficient n a k j * (w.length+2)^(j*9) := by
  obtain ⟨ok,h,e,b,c⟩ := transfer M k _ w (admissible k d _)
  exact ⟨ok,h.trans (language_iff dec k w),e.trans (language_iff dec k w),b,c⟩

theorem uniform (h : InP V) (k : Nat) :
    ∃ (n a : Nat) (M : Machine n a) (j r : Nat), ∀ w : Word,
      let t := write M k j w
      Promised t.out ∧ (Pre t.out ↔ projection V k w) ∧ (Holds t.out ↔ projection V k w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r := by
  obtain ⟨d,n,a,M,dec⟩ := h
  let j := exponent k d
  refine ⟨n,a,M,j,coefficient n a k j + j*9,fun w => ?_⟩
  obtain ⟨ok,p,e,b,c⟩ := project dec k w
  exact ⟨ok,p,e,b,Nat.le_trans c (absorb_coefficient ..)⟩

/-- An extensional source specification. A single binary decider
checks pairs, and the bound is on the unpaired input length. -/
def Verifiable (L : Language) :=
  ∃ (V : Language) (k : Nat), InP V ∧ ∀ w, L w ↔ projection V k w

theorem reduce {L : Language} (h : Verifiable L) :
    ∃ (n a : Nat) (M : Machine n a) (k j r : Nat), ∀ w : Word,
      let t := write M k j w
      Promised t.out ∧ (Pre t.out ↔ L w) ∧ (Holds t.out ↔ L w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r := by
  obtain ⟨V,k,dec,ok⟩ := h
  obtain ⟨n,a,M,j,r,e⟩ := uniform dec k
  refine ⟨n,a,M,k,j,r,fun w => ?_⟩
  obtain ⟨p,x,y,b,c⟩ := e w
  exact ⟨p,x.trans (ok w).symm,y.trans (ok w).symm,b,c⟩

end ATL.Complexity.ATSVerifier.Family.Bounded
