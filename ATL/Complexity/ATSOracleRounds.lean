import ATL.Complexity.ATSSequential

/-! A physical controller will ask only canonical packets without
the certificate suffix. The oracle specification is silent on all
other words. It covers arbitrary earlier answers. -/
namespace ATL.Complexity.ATSOracleRounds
open Encoding ATSSequential

def Exact (O : Word → Bool) (V : Language) (s k : Nat) :=
  ∀ (w : Word) (a : Fin ((w.length+2)^s) → Bool) (r : Fin ((w.length+2)^s)),
    O (input w a r []) = true ↔
      ∃ z : Word, z.length = (w.length+2)^k ∧ V (input w a r z)

def Replies {p : Nat} (O : Word → Bool) (w : Word) (a : Fin p → Bool) :=
  ∀ r : Fin p, O (input w a r []) = a r

theorem exists_replies (O : Word → Bool) (w : Word) (p : Nat) :
    ∃ a : Fin p → Bool, Replies O w a := by
  have aux (i : Nat) (le : i ≤ p) :
      ∃ a : Fin p → Bool, ∀ r : Fin p, r.val < i → O (input w a r []) = a r := by
    induction i with
    | zero => exact ⟨fun _ => false,by simp⟩
    | succ i ih =>
      obtain ⟨a,h⟩ := ih (by omega)
      let b := O (input w a ⟨i,le⟩ [])
      let c (r : Fin p) := if r.val = i then b else a r
      refine ⟨c,fun r hr => ?_⟩
      have e : input w c r [] = input w a r [] :=
        input_eq w [] r (fun j hj => if_neg (by omega))
      rw [e]
      by_cases last : r.val = i
      · have z : r = ⟨i,le⟩ := Fin.ext last
        subst r
        simp only [c,if_true]; rfl
      · rw [show c r = a r from if_neg last]; exact h r (by omega)
  obtain ⟨a,h⟩ := aux p (Nat.le_refl _)
  exact ⟨a,fun r => h r r.isLt⟩

theorem Exact.consistent {O : Word → Bool} {V : Language} {s k : Nat}
    (oracle : Exact O V s k) {w : Word} {a : Fin ((w.length+2)^s) → Bool}
    (h : Replies O w a) :
    ATSSequential.Consistent V w ((w.length+2)^k) a := by
  intro r
  rw [← h r,oracle]

end ATL.Complexity.ATSOracleRounds
