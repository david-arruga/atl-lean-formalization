import ATL.Complexity.FlatRecord

/-! Sample a single path simultaneously for every objective in the input. The first row is independent of the challenge. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))

theorem preserve {f : Tree k p} (l : flat R f) (room : p+(tree f).length < N)
    (len : (windows f []).length+2 ≤ N) (v : Nat → S) :
    ∃ z : Word, z.length = N^2 ∧ row N z 0 = record R σ M (v 0) (tree f) N ∧
      (∀ i : Fin N, coherent k p (tree f) (row N z i.val)) ∧
      ∀ u ∈ windows f [], maskTag u → (inspect R k p N z u ↔ target R σ M u v) := by
  let A := fun u i => sense R σ M (v i) u
  obtain ⟨t,g,e,a⟩ := sampleAll _ len (kind R k)
    (fun u => A (body k u)) (fun u => A (rhs k p u))
  let C := fun i => record R σ M (v (t i)) (tree f) N
  have d : 2 ≤ N := by omega
  have c (i) : (C i).length = N := by simp [C,record]
  refine ⟨ribbon C N,by rw [ribbon_length c,Nat.pow_two],?_,?_,?_⟩
  · rw [ribbon_row c (by omega)]
    simp [C,e]
  · intro i
    rw [ribbon_row c i.isLt]
    exact coherent_record R σ M _ room
  · intro u b m
    obtain ⟨j,o⟩ := operands R l b m
    have eq (w : Word) (s : operand f w) (i : Nat) :
        readAt p N (ribbon C N) w (clip N i) ↔ A w (t i) := by
      rw [readAt,ribbon_row c (by unfold clip; omega)]
      unfold C
      rw [g]
      exact recordValue R σ M _ room (window s)
    rw [inspect,finiteWatch d]
    exact (respect R m (L:=A (body k u) ∘ t) (J:=A (rhs k p u) ∘ t)
      (eq _ j) (fun q => eq _ (o q))).trans (a u b)

end ATL.Complexity.FlatSAT.Temporal
