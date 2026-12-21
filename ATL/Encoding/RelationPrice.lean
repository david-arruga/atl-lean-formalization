import ATL.Encoding.RelationBoard
import ATL.Encoding.ListedBudget

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}

variable (X : Board k p q) (Y : Board k p r) (mask : Fin k.val → Bool)

def count := (source X).target.game.transitionCount

theorem reads (back : Bool) :
    total (compute (table X mask) (table Y mask) back (q*r)) =
      q*r*directions back*(count X*count Y) :=
  explicit_reads (source X).target.game (source Y).target.game mask _ _ back

theorem product_le {n : Nat} (d : Menus n) (B : Nat) (h : ∀ a, (d a).val ≤ B) :
    entries d ≤ B^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [entries,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (tailMenus d) (fun a => h a.succ)) (h 0)

theorem row_le (s : Fin q) (B : Nat) (h : (source X).menuEntries ≤ B) :
    entries (X.rows s).menus ≤ B^k.val := by
  apply product_le
  intro a
  exact Nat.le_trans (GameBounds.one_le_sum (List.finRange k.val)
    (fun i => ((X.rows s).menus i).val) (List.mem_finRange a))
    (Nat.le_trans ((source X).local_choices s) h)

theorem count_le (B : Nat) (h : (source X).menuEntries ≤ B) :
    count X ≤ q*B^k.val := by
  unfold count
  rw [GameBounds.count_eq]
  exact (source X).total_le (fun s => entries (X.rows s).menus) _ (fun s => row_le X s B h)

def probes (back : Bool) :=
  total (compute (table X mask) (table Y mask) back (q*r))

/-- The exponent is uniform over the chosen mask. It depends
on the number of players. -/
theorem probes_le (back : Bool) (B : Nat) (h : q ≤ B) (g : r ≤ B)
    (x : (source X).menuEntries ≤ B) (y : (source Y).menuEntries ≤ B) :
    probes X Y mask back ≤ 2*B^(2*k.val+4) := by
  have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h g)
    (show directions back ≤ 2 by cases back <;> decide))
    (Nat.mul_le_mul (Nat.le_trans (count_le X B x) (Nat.mul_le_mul_right _ h))
      (Nat.le_trans (count_le Y B y) (Nat.mul_le_mul_right _ g)))
  rw [Nat.mul_comm (B*B) 2,Nat.mul_assoc 2,← Nat.pow_two B,
    ← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add] at t
  rw [show 2+(k.val.succ+k.val.succ) = 2*k.val+4 by omega] at t
  rw [probes,reads]
  exact t

end ATL.Encoding.Listed.Relation
