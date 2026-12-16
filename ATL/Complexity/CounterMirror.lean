import ATL.Complexity.CounterDelivery

/-! Relate the mutable banks to the reference counters and to the
unmarked vertices. Exactness determines both eligibility tests. -/
namespace ATL.Complexity.CounterMirror
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

structure Mirror (w : Work) (c : Counters n) (todo : List (Fin n)) : Prop where
  seen : ∀ i : Fin n, w.seen i.val = (c.seen i).toNat
  pending : ∀ i : Fin n, w.pending i.val = c.left i
  exactC : Exact G c
  agree : ∀ i : Fin n, c.seen i = true ↔ i ∉ todo

variable {es g} {w : Work} {c : Counters n} {todo : List (Fin n)}

theorem positive (h : Mirror es w c todo) (v : Fin n) : w.seen v.val ≤ 1 := by
  rw [h.seen]; cases c.seen v <;> decide

theorem ready (h : Mirror es w c todo) (layout : Correct g es) (v : Fin n) :
    take g o t w v.val = true ↔ v ∈ todo ∧ eligible (G).succ o t todo v = true := by
  have fresh : (w.seen v.val == 0) = true ↔ v ∈ todo := by
    have e := h.agree v
    rw [h.seen]
    cases f : c.seen v <;> simp [f] at e ⊢ <;> simp [e]
  rw [take,Bool.and_eq_true,fresh,h.pending,(layout.1 v).1]
  apply and_congr_right
  intro _
  simp only [extend,dif_pos v.isLt,Fin.eta,eligible,Bool.or_eq_true]
  apply or_congr_right
  cases o v with
  | false =>
    simp only [Bool.false_eq_true,if_false,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
      zero_iff G c h.exactC,h.agree]
  | true =>
    simp only [if_true,decide_eq_true_eq,List.any_eq_true,some_iff G c h.exactC,h.agree]

theorem update (h : Mirror es w c todo) (v : Fin n) (mem : v ∈ todo) (k : Nat) :
    Mirror es (fill (declare w v.val) k ((G).pred v)) (mark G c v) (remove v todo) := by
  have fresh : c.seen v = false := Bool.eq_false_iff.mpr (fun f => (h.agree v).mp f mem)
  constructor
  · intro i
    rw [marks]
    by_cases eq : i = v
    · subst i; rw [(seen_mark G c v v).mpr (.inl rfl)]; simp [declare,put]
    · have f : (mark G c v).seen i = c.seen i :=
        Bool.eq_iff_iff.mpr (by simp [seen_mark,eq])
      simp only [declare,put,if_neg (show i.val ≠ v.val by omega),h.seen,f]
  · intro i
    rw [counts,left_mark G c v i fresh]
    exact congrArg (· - ((G).pred v).count i) (h.pending i)
  · exact exact_mark es c v h.exactC
  · intro i
    rw [seen_mark,h.agree]
    by_cases e : i = v <;> simp [remove,e]

end ATL.Complexity.CounterMirror
