import ATL.Complexity.CounterMirror

/-! Initialize from arbitrary bank contents. The vertex with number
zero is popped first. No time for a hidden input queue is assumed. -/
namespace ATL.Complexity.CounterBoot
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

open CounterMirror CounterDelivery
def init (w : Work) (n : Nat) : Nat → Work
  | 0 => w
  | i+1 => init (seed g w n i) n i

theorem cell (w : Work) (n k i : Nat) (le : k ≤ n) (lt : i < n) :
    let z := init g w n k
    z.seen i = (if i < k then 0 else w.seen i) ∧
    z.pending i = (if i < k then g.out.degree i else w.pending i) ∧
    z.stack (n-i) = (if i < k then i else w.stack (n-i)) := by
  induction k generalizing w with
  | zero => simp [init]
  | succ k ih =>
    rw [init]
    dsimp only
    obtain ⟨a,b,c⟩ := ih (seed g w n k) (by omega)
    rw [a,b,c]
    by_cases h : i < k
    · simp [h,show i < k+1 by omega]
    · by_cases e : i = k
      · subst i; simp [seed,put]
      · simp [h,seed,put,e,show ¬ i < k+1 by omega,show n-i ≠ n-k by omega]

theorem stack (w : Work) (xs : List (Fin n))
    (len : xs.length ≤ n)
    (ord : ∀ i (h : i < xs.length), xs[i].val = n-xs.length+i) :
    Stores (init g w n n).stack xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have f := ord 0 (by simp)
    simp only [List.getElem_cons_zero,List.length_cons,Nat.add_zero] at f
    rw [List.length_cons] at len
    rw [Stores,← show n-x.val = xs.length+1 by omega]
    refine ⟨?_,ih (by omega) ?_⟩
    · simpa only [if_pos x.isLt] using (cell g w n n x.val (by omega) x.isLt).2.2
    · intro i h
      have u := ord (i+1) (by simp [h])
      rw [List.getElem_cons_succ,List.length_cons] at u
      omega

theorem reset (w : Work) (layout : Correct g es) (room : n ≤ B) (cap : es.length ≤ B)
    (k : Nat) (le : k ≤ n) :
    Path M B ⟨.init k,w⟩ (k+1) ⟨.pop n,init g w n k⟩ := by
  induction k generalizing w with
  | zero => exact .step rfl room (.refl _)
  | succ k ih =>
    obtain ⟨d,c⟩ := layout.1 ⟨k,le⟩
    have l := limit c
    have u : g.out.degree k ≤ B := Nat.le_trans (Nat.le_of_eq d) (Nat.le_trans l.2 cap)
    exact .step rfl ⟨le,room,u⟩ (ih _ (by omega))

theorem startState (w : Work) (layout : Correct g es) (cap : es.length ≤ B) :
    let z := init g w n n
    Mirror es z (start G) (List.finRange n) ∧ Small n B z ∧ Stores z.stack (List.finRange n) := by
  have e (i : Fin n) : (init g w n n).seen i.val = 0 ∧
      (init g w n n).pending i.val = ((G).succ i).length := by
    have h := cell g w n n i.val (by omega) i.isLt
    simp [i.isLt,(layout.1 i).1] at h
    exact ⟨h.1,h.2.1⟩
  refine ⟨⟨?_,?_,exact_start _,?_⟩,?_,stack g w _ (by simp) ?_⟩
  · intro i; simp [start,Counters.seen,Attractor.Indexed.read,(e i).1]
  · intro i; simp [start,Counters.left,Attractor.Indexed.read,(e i).2]
  · intro i; simp [start,Counters.seen,Attractor.Indexed.read,List.mem_finRange]
  · intro i
    rw [(e i).2]
    exact Nat.le_trans (limit (layout.1 i).2).2 cap
  · intro i h; simp

end ATL.Complexity.CounterBoot
