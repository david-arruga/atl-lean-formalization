import ATL.Complexity.HardPolynomial
import ATL.Complexity.ConfigurationBound
import ATL.Complexity.SATFullDecision

/-! Polynomial many-one reductions use the existing deterministic
transducer. The final implications require a writer with a proved clock. -/
namespace ATL.Complexity.HardWriter
open Encoding HardReduction HardWord

def Timed (f : Word → Word) : Prop :=
  ∃ n a, ∃ T : Transducer n a, ∃ j : Nat, ∀ w,
    ∃ t ≤ (w.length+2)^j, T.FirstHalt w t ∧ T.output w t = f w

def Reduces (L K : Language) : Prop :=
  ∃ f, Timed f ∧ ∀ w, K (f w) ↔ L w

def Hard (K : Language) : Prop := ∀ L, InEXPTIME L → Reduces L K

theorem ofSpace {f : Word → Word} (h : LogSpaceMap f) : Timed f := by
  obtain ⟨n,a,T,c,ht⟩ := h
  refine ⟨n,a,T,n + (1 + (c + c*(3+a))),fun w => ?_⟩
  obtain ⟨t,halt,time,out⟩ := ht.poly_time w
  exact ⟨t,by omega,halt,out⟩

theorem necessary {f : Word → Word} (h : Timed f) :
    ∃ j : Nat, ∀ w, (f w).length ≤ (w.length+2)^j := by
  obtain ⟨_,_,T,j,ht⟩ := h
  refine ⟨j,fun w => ?_⟩
  obtain ⟨t,le,_,out⟩ := ht w
  rw [← out]
  exact Nat.le_trans (T.output_length w t) le

def target {n a : Nat} (M : Machine n a) (k : Nat) (w : Word) :=
  output M w ((w.length+2)^k)

theorem hard_of_writer (writer : ∀ {n a : Nat} (M : Machine n a) (k : Nat),
    Timed (target M k)) : Hard SATInput.language := by
  intro L h
  obtain ⟨k,n,a,M,hm⟩ := semantic h
  exact ⟨target M k,writer M k,fun w => (HardWord.correct ..).trans (hm w)⟩

theorem complete_of_writer (writer : ∀ {n a : Nat} (M : Machine n a) (k : Nat),
    Timed (target M k)) : InEXPTIME SATInput.language ∧ Hard SATInput.language :=
  ⟨SATFullDecision.membership,hard_of_writer writer⟩

end ATL.Complexity.HardWriter
