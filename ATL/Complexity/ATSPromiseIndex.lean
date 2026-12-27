import ATL.Complexity.ATSPromiseCompare
import ATL.Complexity.ATSPrintIndexRuns

/-! A bounded inverse of the existing address writer. Enumerate
the alphabet of indices, never all strings of input length. Only
the matching candidate contributes its unary value. -/
namespace ATL.Complexity.ATSPromise.Address
open Encoding ATSStack ATSRetained.Family
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {n : X → Nat} {i : (x : X) → Fin (n x)}

def wire : ATSPrintIndex.K → Option (Unit ⊕ Unit)
  | .size => some (.inl ())
  | .input => some (.inr ())
  | _ => none

theorem emit (a : Num C n) (b : Num C (fun x => (i x).val)) :
    Emit C (fun x => putIndex (i x) []) := by
  apply (a.pair b).pass ATSPrintIndex.program wire .output 14 1
  intro x l fit
  have eq : ATSPrintIndex.program.enter wire (Sum.elim (fun _ : Unit => unary (n x))
      (fun _ : Unit => unary (i x).val)) = ATSPrintIndex.ready .start (n x) (i x).val [] := by
    unfold Program.enter ATSPrintIndex.ready ATSPrintIndex.cfg
    congr 1
    funext j
    cases j <;> rfl
  have h : (unary (n x)).length ≤ l := fit (.inl ())
  rw [unary,List.length_replicate] at h
  dsimp only
  rw [eq,Nat.pow_one]
  exact ⟨_,(ATSPrintIndex.path (i x) []).mono (by omega),rfl,rfl⟩

theorem width (a : Num C n) (h : ∀ x, 0 < n x) :
    Num C (fun x => indexWidth (n x)) := by
  have e := size (emit (i:=fun x => ⟨0,h x⟩) a (constant C 0))
  simpa only [putIndex_length,List.length_nil,Nat.add_zero] using e

def candidate {n : Nat} (i j : Fin n) :=
  if putIndex j [] == putIndex i [] then unary j.val else []

theorem unique {n : Nat} (i : Fin n) (xs : List (Fin n)) (h : xs.Nodup) :
    xs.flatMap (candidate i) = if i ∈ xs then unary i.val else [] := by
  have eq (j : Fin n) : (putIndex j [] == putIndex i []) = true ↔ j = i := by
    rw [beq_iff_eq]
    constructor
    · intro e
      apply Fin.ext
      rw [← IndexOrder.index,← IndexOrder.index i,e]
    · rintro rfl; rfl
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons,ih h.2]
    by_cases u : i = j
    · subst j
      simp [candidate,h.1]
    · simp [candidate,eq,u,Ne.symm u]

theorem read (a : Num C n) {w : X → Word} (h : Emit C (fun x => putIndex (i x) [] ++ w x)) :
    Num C (fun x => (i x).val) ∧ Emit C w := by
  have z := width a (fun x => Nat.zero_lt_of_lt (i x).isLt)
  constructor
  · have eq (x : X) : unary (i x).val = (List.finRange (n x)).flatMap (candidate (i x)) := by
      rw [unique _ _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]
    unfold Num
    simp only [eq]
    apply enumerate a (f:=fun x => candidate (i x))
    have q := emit (C:=extend a) (n:=fun t => n t.1) (i:=fun t => t.2)
      (lift a a) (index a)
    have b := Compare.prefixBit (v:=fun t => putIndex (i t.1) []) (w:=fun t => w t.1)
      q (lift a h) (by intro t; simp [putIndex_length])
    exact branch b (index a) (fixed _ [])
  · have t : Emit C (fun x => (putIndex (i x) [] ++ w x).drop (indexWidth (n x))) :=
      suffix z h (fun _ => false) true
    have e (x : X) : (putIndex (i x) [] ++ w x).drop (indexWidth (n x)) = w x := by
      have l : (putIndex (i x) []).length = indexWidth (n x) := by simp [putIndex_length]
      exact l ▸ List.drop_left
    simpa only [e] using t

end ATL.Complexity.ATSPromise.Address
