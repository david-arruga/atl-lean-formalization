import ATL.Complexity.CounterBoot

/-! Charge a pop to queue length. Reserve all future notifications
against incoming occurrences of unmarked vertices. -/
namespace ATL.Complexity.CounterStep
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

open CounterMirror CounterDelivery
variable (v : Fin n) (todo tail : List (Fin n)) (w : Work) (c : Counters n)

theorem reserve (mem : v ∈ todo) :
    ((G).pred v).length + visits G (remove v todo) ≤ visits G todo := by
  induction todo with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : i = v
    · subst i
      have drop (ys : List (Fin n)) : visits G (remove v ys) ≤ visits G ys := by
        induction ys with
        | nil => exact Nat.le_refl _
        | cons j ys step =>
          by_cases eq : j = v
          · simp only [remove,List.filter_cons,eq,ne_eq,not_true_eq_false,decide_false,
              Bool.false_eq_true,if_false,visits] at *
            omega
          · simp [remove,eq,visits] at *; omega
      simp [visits,remove] at *
      exact drop l
    · have h' := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simp [remove,h,visits] at *
      omega

def Enabled := v ∈ todo ∧ eligible (build es).succ o t todo v = true

variable (layout : Correct g es) (room : n ≤ B) (cap : es.length ≤ B)
    (h : Mirror es w c todo) (small : Small n B w) (stored : Stores w.stack (v :: tail))
    (budget : tail.length+1+visits (build es) todo ≤ B)
include layout room cap h small stored budget

theorem pop :
    let k := ((G).pred v).length+tail.length
    Path M B ⟨.pop (tail.length+1),w⟩ 1
      (if take g o t w v.val then ⟨.sendRow (g.incoming.head v.val) k k,declare w v.val⟩
       else ⟨.pop tail.length,w⟩) := by
  rw [Stores] at stored
  have one := positive h v
  have low := small v
  obtain ⟨d,a⟩ := layout.1 v
  obtain ⟨e,b⟩ := layout.2 v
  have x := limit a
  have y := limit b
  refine .step rfl ?_ ?_
  · simp only [machine,legal,stored.1]
    refine ⟨by omega,v.isLt,room,one,low,by omega,?_⟩
    intro hit
    have := reserve es v todo ((ready o t h layout v).mp hit).1
    omega
  · simp only [machine,tick,stored.1,e,Nat.add_comm tail.length ((G).pred v).length]
    exact .refl _

theorem skip (no : ¬ Enabled es o t v todo) :
    Path M B ⟨.pop (tail.length+1),w⟩ 1 ⟨.pop tail.length,w⟩ := by
  have z := pop es g o t B v todo tail w c layout room cap h small stored budget
  have a : take g o t w v.val = false := Bool.eq_false_iff.mpr (fun f =>
    no ((ready o t h layout v).mp f))
  simpa only [a,Bool.false_eq_true,if_false] using z

theorem expand (yes : Enabled es o t v todo) :
    let ys := (G).pred v
    let next := fill (declare w v.val) tail.length ys
    Path M B ⟨.pop (tail.length+1),w⟩ (1+(ys.length+1)) ⟨.pop (ys ++ tail).length,next⟩ ∧
    Mirror es next (mark G c v) (remove v todo) ∧ Small n B next ∧
    Stores next.stack (ys ++ tail) := by
  have z := pop es g o t B v todo tail w c layout room cap h small stored budget
  have r := reserve es v todo yes.1
  have a := (ready o t h layout v).mpr yes
  simp only [a,if_true] at z
  dsimp only
  rw [List.length_append]
  refine ⟨join z (path g o t B _ _ _ _ _ _ (layout.2 v).2 cap room
    (Nat.le_refl _) (by omega) small),update h v yes.1 _,?_,order _ _ _ ?_⟩
  · intro i
    rw [counts]
    exact Nat.le_trans (Nat.sub_le ..) (small i)
  · rw [Stores] at stored
    exact stored.2

end ATL.Complexity.CounterStep
