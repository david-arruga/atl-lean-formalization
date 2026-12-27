import ATL.Complexity.ATSPrintIndexSyntax

/-! Fragment and mask loops with bounds on actual stack transitions.
Only the constant table has an indexed field. -/
namespace ATL.Complexity.ATSPrintIndex.Syntax
open Encoding ATSStack

variable (seq : Bool) (k d v : Nat) (w : Word) (f : Part)
local notation "go" => Program.Path (printer seq)

theorem part (n : Nat) (h : n ≤ (bits f).length) :
    go (cell (.write f ⟨n,Nat.lt_of_le_of_lt h (finite f)⟩) k 0 d v w) (n+1)
      (cell (resume f) k 0 d v ((bits f).take n ++ w)) := by
  induction n generalizing w with
  | zero => exact one rfl (by intro j; cases j <;> rfl)
  | succ n ih =>
    have l : n < (bits f).length := h
    have p : go (cell (.write f ⟨n+1,Nat.lt_of_le_of_lt h (finite f)⟩) k 0 d v w) 1
        (cell (.write f ⟨n,Nat.lt_trans l (finite f)⟩) k 0 d v
          ((bits f)[n]?.getD false :: w)) :=
      one rfl (by intro j; cases j <;> rfl)
    rw [List.getElem?_eq_getElem l] at p
    rw [List.take_succ_eq_append_getElem l,List.append_assoc,List.singleton_append]
    exact (p.trans (ih _ (by omega))).mono (by omega)

theorem fragment :
    go (cell (send f) k 0 d v w) 21 (cell (resume f) k 0 d v (bits f ++ w)) := by
  have p := part seq k d v w f (bits f).length (Nat.le_refl _)
  rw [List.take_length] at p
  exact p.mono (finite f)

theorem fill (u : Nat) :
    go (cell (.mask f) k u d v w) (k+1)
      (cell (.reload f) 0 (k+u) d v (unary k ++ w)) := by
  induction k generalizing w u with
  | zero =>
    rw [Nat.zero_add u]
    exact one rfl (by intro j; cases j <;> rfl)
  | succ k ih =>
    have p : go (cell (.mask f) (k+1) u d v w) 1
        (cell (.mask f) k (u+1) d v (true :: w)) :=
      one rfl (by intro j; cases j <;> rfl)
    rw [show k.succ+u = k+(u+1) by omega]
    have e : unary (k+1) ++ w = unary k ++ (true :: w) := by
      unfold unary
      rw [← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [e]
    exact (p.trans (ih _ _)).mono (by omega)

theorem reload (u : Nat) :
    go (cell (.reload f) k u d v w) (u+1)
      (cell (send f) (k+u) 0 d v w) := by
  induction u generalizing k with
  | zero => exact one rfl (by intro j; cases j <;> rfl)
  | succ u ih =>
    have p : go (cell (.reload f) k (u+1) d v w) 1
        (cell (.reload f) (k+1) u d v w) :=
      one rfl (by intro j; cases j <;> rfl)
    rw [show k+u.succ = (k+1)+u by omega]
    exact (p.trans (ih _)).mono (by omega)

theorem masked :
    go (cell (.mask f) k 0 d v w) (2*k+23)
      (cell (resume f) k 0 d v (bits f ++ (unary k ++ w))) := by
  have p := fill seq k d v w f 0
  have j := reload seq 0 d v (unary k ++ w) f k
  rw [Nat.zero_add] at j
  exact ((p.trans j).trans (fragment seq k d v _ f)).mono (by omega)

end ATL.Complexity.ATSPrintIndex.Syntax
