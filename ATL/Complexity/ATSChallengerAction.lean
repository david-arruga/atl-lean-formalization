import ATL.Complexity.ATSChallengerPath

/-! The selected block can be any fixed sixteen bits.
The challenger sets all eight payloads in this block. -/
namespace ATL.Complexity.ATSFlagScan.Burst
open Encoding ATSStack
variable (mid : Word) (many : Bool) (u v : Word)
local notation "atQ" => pos u v
local notation "run" => Program.Path (machine mid many)

theorem fill (n s t : Nat) (r : Word) :
    run (atQ .fill n 0 s t r) (t+1) (atQ .pre (n+t) 0 s 0 r) := by
  induction t generalizing n with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ t ih =>
    have step : run (atQ .fill n 0 s t.succ r) 1 (atQ .fill (n+1) 0 s t r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show n+t.succ = n+1+t by omega]
    exact (step.trans (ih _)).mono (by omega)

theorem pre (len : mid.length = 16) (n i s : Nat) (r : Word) :
    run (atQ .pre n i s 0 r) (17*s+1)
      (atQ .zero (n+s) (i+s) 0 0 (blanks s ++ r)) := by
  induction s generalizing n i r with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ s ih =>
    have step : run (atQ .pre n i s.succ 0 r) 1
        (atQ (.burst .earlier 15) (n+1) (i+1) s 0 r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [blanks_end,List.append_assoc,show n+s.succ = n+1+s by omega,
      show i+s.succ = i+1+s by omega]
    exact ((step.trans (burst mid many u v len .earlier _ _ _ _ _)).trans
      (ih (n+1) (i+1) (block false ++ r))).mono (by omega)

theorem action (len : mid.length = 16) (n j : Nat) (lt : j < n) (r : Word) :
    run (atQ .start n j 0 0 r) (18*n+5)
      (atQ (if many then .action else .done) n j 0 0 (packet n j mid ++ r)) := by
  let a := n-1-j
  have start : run (atQ .start n j 0 0 r) 1 (atQ .skip n j 0 0 (false :: r)) :=
    single rfl (by intro k; cases k <;> rfl)
  have sk := skip mid many u v a j 0 (false :: r)
  rw [Nat.zero_add,show a+1+j = n by omega] at sk
  have po := post mid many u v len a j 0 (false :: r)
  rw [Nat.zero_add] at po
  have h := ((((start.trans sk).trans po).trans (fill mid many u v 1 j a _)).trans
    (pre mid many u v len (1+a) 0 j _))
  rw [Nat.zero_add,show 1+a+j = n by omega] at h
  let z := blanks j ++ (mid ++ (blanks a ++ false :: r))
  have b : run (atQ .zero n j 0 0 z) 1 (atQ .tag n j 0 0 (false :: z)) :=
    single rfl (by intro k; cases k <;> rfl)
  have c : run (atQ .tag n j 0 0 (false :: z)) 1
      (atQ (if many then .action else .done) n j 0 0 (true :: false :: z)) :=
    single rfl (by intro k; cases k <;> rfl)
  simp only [packet,List.append_assoc,List.cons_append,List.nil_append]
  exact ((h.trans b).trans c).mono (by omega)

open ATSClauses

theorem challenger_path {m n : Nat} (x : Instance m n) (j : Fin n) (r : Word) :
    (machine (block true) false).Path (atQ .start n j.val 0 0 r) (18*n+5)
      (atQ .done n j.val 0 0 (flags (One.choices x none none j) ++ r)) := by
  rw [exact_challenge]
  exact action _ false u v rfl n j.val j.isLt r

end ATL.Complexity.ATSFlagScan.Burst
