import ATL.Complexity.CounterStep

/-! Simulate the reference attractor. The length of the live stack
plus unspent incoming occurrences bounds the stack pointer. A second
charge per occurrence pays for the later pop. -/
namespace ATL.Complexity.CounterTrace
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

open CounterMirror CounterDelivery CounterStep

def potential (todo queue : List (Fin n)) :=
  queue.length + 2*visits G todo + todo.length

def final (todo queue : List (Fin n)) :=
  Attractor.run (G).succ (G).pred o t todo queue

theorem next (todo tail : List (Fin n)) (v : Fin n) (yes : Enabled es o t v todo) :
    final es o t todo (v :: tail) =
      final es o t (remove v todo) ((G).pred v ++ tail) := by
  unfold final
  rw [Attractor.run,dif_pos yes.1,if_pos yes.2]

theorem same (todo tail : List (Fin n)) (v : Fin n) (no : ¬ Enabled es o t v todo) :
    final es o t todo (v :: tail) = final es o t todo tail := by
  unfold final
  rw [Attractor.run]
  by_cases h : v ∈ todo
  · rw [dif_pos h,if_neg (fun e => no ⟨h,e⟩)]
  · rw [dif_neg h]

theorem trace (layout : Correct g es) (room : n ≤ B) (cap : es.length ≤ B)
    (todo queue : List (Fin n)) (w : Work) (c : Counters n)
    (h : Mirror es w c todo) (small : Small n B w) (stored : Stores w.stack queue)
    (budget : queue.length+visits G todo ≤ B) :
    ∃ d ≤ potential es todo queue + 1, ∃ z,
      Path M B ⟨.pop queue.length,w⟩ d ⟨.done,z⟩ ∧
        ∀ i : Fin n, z.seen i.val = 1 ↔ i ∉ final es o t todo queue := by
  cases eq : queue with
  | nil =>
    refine ⟨1,by omega,w,.step rfl trivial (.refl _),?_⟩
    intro i
    rw [h.seen,final,Attractor.run,← h.agree]
    cases c.seen i <;> decide
  | cons v tail =>
    rw [eq] at budget stored
    rw [List.length_cons] at budget
    by_cases yes : Enabled es o t v todo
    · have a := reserve es v todo yes.1
      have l := remove_lt v todo yes.1
      obtain ⟨p,h',f,y⟩ := expand es g o t B v todo tail w c layout room cap h small stored budget yes
      obtain ⟨d,k,z,u,b⟩ := trace layout room cap (remove v todo) ((G).pred v ++ tail)
        _ _ h' f y (by rw [List.length_append]; omega)
      rw [next es o t todo tail v yes]
      refine ⟨_,?_,z,join p u,b⟩
      simp only [potential,List.length_append,List.length_cons] at k ⊢
      omega
    · have p := skip es g o t B v todo tail w c layout room cap h small stored budget yes
      rw [Stores] at stored
      obtain ⟨d,k,z,u,b⟩ := trace layout room cap todo tail w c h small stored.2 (by omega)
      rw [same es o t todo tail v yes]
      refine ⟨_,?_,z,join p u,b⟩
      simp only [potential,List.length_cons] at k ⊢
      omega
termination_by potential es todo queue
decreasing_by all_goals subst queue; simp only [potential,List.length_append,List.length_cons]; omega

end ATL.Complexity.CounterTrace
