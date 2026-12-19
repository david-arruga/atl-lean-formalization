import ATL.Encoding.ListedCachedCompiler

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local


def fee (n : Nat) := n + (build n).visits + indexWidth n

theorem fee_identity (n : Nat) :
    fee n + ones (build n).digits = 3*n + indexWidth n := by
  have := visits_exact n
  unfold fee
  omega

variable {α : Type}

theorem stage_success (p : Block.Positive) (r : Word)
    (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat)
    (b : Nat) (h : ∀ c, (f p c r).2 = b) :
    (stage (putHeader p.val r) f).2 = fee p.val + b := by
  have yes : (scan (putHeader p.val r)).out = some (p,r) := by
    simp [scan_suffix,Scan.out,p.property]
  simp only [stage]
  split
  · rename_i e; rw [yes] at e; contradiction
  · rename_i a t e
    rw [yes] at e
    cases e
    simp only [h,Cache.size_eq,fee,scan_suffix]

theorem stage_failure (n : Nat)
    (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat) :
    (stage (List.replicate n true) f).2 = n + (build n).visits := by
  simp only [stage]
  split
  · rw [unterminated]
  · rename_i e; simp [unterminated,Scan.out] at e

theorem stage_zero (r : Word)
    (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat) :
    (stage (false :: r) f).2 = 0 := by
  simp only [stage]
  split
  · rfl
  · rename_i e; simp [Scan.out,scan] at e

def signature (k p q : Block.Positive) (r : Word) :=
  putHeader k.val (putHeader p.val (putHeader q.val r))

theorem signature_cost (k p q : Block.Positive) (r : Word) :
    (execute (signature k p q r)).2 = fee k.val + (fee p.val + fee q.val) := by
  change (prepareFrame _).2 = _
  unfold prepareFrame signature
  apply stage_success k
  intro _
  apply stage_success p
  intro _
  rw [← Nat.add_zero (fee q.val)]
  apply stage_success q
  exact fun _ => rfl

theorem truncated_third (k p : Block.Positive) (n : Nat) :
    (execute (putHeader k.val (putHeader p.val (List.replicate n true)))).2 =
      fee k.val + (fee p.val + (n + (build n).visits)) := by
  change (prepareFrame _).2 = _
  unfold prepareFrame
  apply stage_success k
  intro _
  apply stage_success p
  intro _
  exact stage_failure ..

theorem zero_third (k p : Block.Positive) (r : Word) :
    (execute (putHeader k.val (putHeader p.val (false :: r)))).2 =
      fee k.val + fee p.val := by
  change (prepareFrame _).2 = _
  unfold prepareFrame
  apply stage_success k
  intro _
  rw [← Nat.add_zero (fee p.val)]
  apply stage_success p
  intro _
  exact stage_zero ..

end ATL.Encoding.Listed.Wire.Pull.Header
