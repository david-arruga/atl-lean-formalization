import ATL.Complexity.ATSRoundWitnessMachine

/-! Any fixed polynomial-time round verifier induces one oracle in
the bounded projection class. The same oracle supports all numbers
of rounds and arbitrary supplied previous flags. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack ATSVerifier.Family

theorem polynomial {V : Language} (h : InP V) (k : Nat) : InP (language V k) := by
  obtain ⟨d,n,a,M,dec⟩ := h
  exact (program M k).inP (degree k d) (decides M k dec)

theorem verifiable {V : Language} (h : InP V) (k : Nat) :
    Bounded.Verifiable (fun u => oracle V k u = true) :=
  ⟨language V k,k,polynomial h k,projection V k⟩

theorem uniform {V : Language} (h : InP V) (k : Nat) :
    ∃ O : Word → Bool, Bounded.Verifiable (fun u => O u = true) ∧
      ∀ (s : Nat) (w : Word) (a : Fin ((w.length+2)^s) → Bool)
        (r : Fin ((w.length+2)^s)),
        O (ATSSequential.input w a r []) = true ↔
          ∃ z : Word, z.length = (w.length+2)^k ∧ V (ATSSequential.input w a r z) :=
  ⟨_,verifiable h k,fun s => exact_query V s k⟩

end ATL.Complexity.ATSRoundWitness
