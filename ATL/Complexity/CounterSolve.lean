import ATL.Complexity.CounterTrace

/-! A bounded indexed solve from arbitrary work banks. Initialization,
all duplicate pops and all notification writes are included. -/
namespace ATL.Complexity.CounterSolve
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

open CounterBoot CounterTrace

theorem solveAll (layout : Correct g es) (room : n + es.length ≤ B) (w : Work) :
    ∃ d ≤ 3*n+2*es.length+2, ∃ z,
      Path M B ⟨.init n,w⟩ d ⟨.done,z⟩ ∧
        ∀ i : Fin n, z.seen i.val = 1 ↔ (solve es o t).counters.seen i = true := by
  have v := visits_le_edges es (List.finRange n) (List.nodup_finRange _)
  have a : n ≤ B := by omega
  have b : es.length ≤ B := by omega
  have p := reset es g o t B w layout a b n (Nat.le_refl _)
  obtain ⟨h,s,st⟩ := startState es g B w layout b
  obtain ⟨d,l,z,r,e⟩ := trace es g o t B layout a b _ _ _ _ h s st
    (by rw [List.length_finRange]; omega)
  rw [List.length_finRange] at r
  simp only [potential,List.length_finRange] at l
  exact ⟨_,by omega,z,join p r,fun i => (e i).trans ((solve_spec es o t).2 i).symm⟩

def run (w : Work) (fuel : Nat) :=
  iterate (machine g o t).tick fuel ⟨PC.init n,w⟩

theorem stable (s : State) (halt : (machine g o t).halt s = true) (d : Nat) :
    iterate (machine g o t).tick d s = s := by
  have h : (machine g o t).tick s = s := by
    obtain ⟨pc,w⟩ := s
    cases pc <;> simp [machine,tick] at halt ⊢
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate,h,ih]

theorem after {α : Type} (f : α → α) (s : α) (d l : Nat) :
    iterate f (d+l) s = iterate f l (iterate f d s) := by
  induction d generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih => rw [Nat.succ_add,iterate,ih]; rfl

theorem executable (layout : Correct g es) (w : Work) (i : Fin n) :
    (run g o t w (3*n+2*es.length+2)).w.seen i.val = 1 ↔
      (solve es o t).counters.seen i = true := by
  obtain ⟨d,l,z,h,f⟩ := solveAll es g o t _ layout (Nat.le_refl _) w
  rw [run,← Nat.add_sub_of_le l,after,result h,stable g o t _ rfl]
  exact f i

end ATL.Complexity.CounterSolve
