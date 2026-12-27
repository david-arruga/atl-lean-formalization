import ATL.Complexity.ATSChallengerAction

/-! A complete menu from a single unary clause count. The current action
index is internal. It decreases between successive calls to the writer. -/
namespace ATL.Complexity.ATSFlagScan.Burst
open Encoding ATSStack
variable (mid : Word) (u v : Word)
local notation "atQ" => pos u v
local notation "run" => Program.Path (machine mid true)

theorem copy (n i t : Nat) (r : Word) :
    run (atQ .copy n i 0 t r) (n+1)
      (atQ .restore 0 (i+n) 0 (t+n) r) := by
  induction n generalizing i t with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ n ih =>
    have step : run (atQ .copy n.succ i 0 t r) 1 (atQ .copy n (i+1) 0 (t+1) r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show i+n.succ = i+1+n by omega,show t+n.succ = t+1+n by omega]
    exact (step.trans (ih _ _)).mono (by omega)

theorem restore (n i t : Nat) (r : Word) :
    run (atQ .restore n i 0 t r) (t+1) (atQ .loop (n+t) i 0 0 r) := by
  induction t generalizing n with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ t ih =>
    have step : run (atQ .restore n i 0 t.succ r) 1 (atQ .restore (n+1) i 0 t r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show n+t.succ = n+1+t by omega]
    exact (step.trans (ih _)).mono (by omega)

def series (mid : Word) (n i : Nat) :=
  (List.range i).flatMap (fun j => true :: packet n j mid)

theorem loop (len : mid.length = 16) (n i : Nat) (le : i ≤ n) (r : Word) :
    run (atQ .loop n i 0 0 r) (i*(18*n+7)+1)
      (atQ .done n 0 0 0 (series mid n i ++ r)) := by
  induction i generalizing r with
  | zero =>
    rw [Nat.zero_mul]
    exact single rfl (by intro k; cases k <;> rfl)
  | succ i ih =>
    have step : run (atQ .loop n i.succ 0 0 r) 1 (atQ .start n i 0 0 r) :=
      single rfl (by intro k; cases k <;> rfl)
    have tag : run (atQ .action n i 0 0 (packet n i mid ++ r)) 1
        (atQ .loop n i 0 0 (true :: (packet n i mid ++ r))) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [series,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.cons_append,Nat.succ_mul]
    exact (((step.trans (action mid true u v len n i le r)).trans tag).trans
      (ih (by omega) _)).mono (by omega)

def budget (n : Nat) := n*(18*n+7)+2*n+4

theorem series_path (len : mid.length = 16) (n : Nat) (r : Word) :
    run (atQ .menu n 0 0 0 r) (budget n)
      (atQ .done n 0 0 0 (series mid n n ++ false :: r)) := by
  have step : run (atQ .menu n 0 0 0 r) 1 (atQ .copy n 0 0 0 (false :: r)) :=
    single rfl (by intro k; cases k <;> rfl)
  have a := copy mid u v n 0 0 (false :: r)
  have b := restore mid u v 0 n n (false :: r)
  rw [Nat.zero_add] at a b
  exact (((step.trans a).trans b).trans (loop mid u v len n n (Nat.le_refl _) _)).mono
    (by unfold budget; omega)

open ATSClauses

theorem menu_eq {m n : Nat} (x : Instance m n) :
    menu (One.moves x none none) = series (block true) n n ++ [false] := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  unfold menu pack One.moves series
  rw [← h,List.flatMap_map,List.flatMap_map]
  congr 2
  funext i
  change true :: flags (One.choices x none none i) = _
  exact congrArg (List.cons true) (exact_challenge x i)

theorem menu_path {m n : Nat} (x : Instance m n) (r : Word) :
    (machine (block true) true).Path (atQ .menu n 0 0 0 r) (budget n)
      (atQ .done n 0 0 0 (menu (One.moves x none none) ++ r)) := by
  rw [menu_eq,List.append_assoc]
  exact series_path _ u v rfl n r

end ATL.Complexity.ATSFlagScan.Burst
