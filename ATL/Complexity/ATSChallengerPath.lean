import ATL.Complexity.ATSChallengerMachine

/-! Individual bursts, the two inactive regions and the marked block.
All counters are restored, including the zero guards on the input. -/
namespace ATL.Complexity.ATSFlagScan.Burst
open Encoding ATSStack
variable (mid : Word) (many : Bool) (u v : Word)
local notation "atQ" => pos u v
local notation "run" => Program.Path (machine mid many)

theorem single {w : Word} {b : Bool} {x y : State Q Track Bool}
    (c : ((machine w b).tick x).control = y.control)
    (s : ∀ i, ((machine w b).tick x).stacks i = y.stacks i) :
    (machine w b).Path x 1 y := by
  apply Program.Path.step
  generalize (machine w b).tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

theorem pulse (p : Part) (n i s t : Nat) (r : Word)
    (k : Nat) (h : k < 16) (l : k < (segment mid p).length) :
    run (atQ (.burst p ⟨k,h⟩) n i s t r) (k+1)
      (atQ (next p) n i s t (((segment mid p).take (k+1)) ++ r)) := by
  rw [List.take_succ_eq_append_getElem l,List.append_assoc,List.singleton_append]
  induction k generalizing r with
  | zero =>
    have step : run (atQ (.burst p ⟨0,h⟩) n i s t r) 1
        (atQ (next p) n i s t (((segment mid p)[0]?.getD false)::r)) :=
      single rfl (by intro a; cases a <;> rfl)
    rw [List.getElem?_eq_getElem l,Option.getD_some] at step
    exact step
  | succ k ih =>
    have step : run (atQ (.burst p ⟨k+1,h⟩) n i s t r) 1
        (atQ (.burst p ⟨k,by omega⟩) n i s t
          (((segment mid p)[k+1]?.getD false)::r)) :=
      single rfl (by intro a; cases a <;> rfl)
    rw [List.getElem?_eq_getElem l,Option.getD_some] at step
    rw [List.take_succ_eq_append_getElem (by omega : k < (segment mid p).length),
      List.append_assoc,List.singleton_append]
    exact (step.trans (ih _ (by omega) (by omega))).mono (by omega)

theorem burst (len : mid.length = 16) (p : Part) (n i s t : Nat) (r : Word) :
    run (atQ (.burst p 15) n i s t r) 16
      (atQ (next p) n i s t (segment mid p ++ r)) := by
  have h : (segment mid p).length = 16 := by
    cases p <;> first | exact len | rfl
  have a := pulse mid many u v p n i s t r 15 (by decide) (by omega)
  rw [List.take_of_length_le (by omega)] at a
  exact a

theorem skip (a j s : Nat) (r : Word) :
    run (atQ .skip (a+1+j) j s 0 r) (j+1) (atQ .post a 0 (s+j) 0 r) := by
  induction j generalizing s with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ j ih =>
    have step : run (atQ .skip (a+1+j.succ) j.succ s 0 r) 1
        (atQ .skip (a+1+j) j (s+1) 0 r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show s+j.succ = s+1+j by omega]
    exact (step.trans (ih _)).mono (by omega)

theorem post (len : mid.length = 16) (a s t : Nat) (r : Word) :
    run (atQ .post a 0 s t r) (17*a+17)
      (atQ .fill 1 0 s (t+a) (mid ++ (blanks a ++ r))) := by
  induction a generalizing t r with
  | zero =>
    have step : run (atQ .post 0 0 s t r) 1 (atQ (.burst .center 15) 1 0 s t r) :=
      single rfl (by intro k; cases k <;> rfl)
    exact step.trans (burst mid many u v len .center _ _ _ _ _)
  | succ a ih =>
    have step : run (atQ .post (a+1) 0 s t r) 1 (atQ (.burst .later 15) a 0 s (t+1) r) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [blanks_end,List.append_assoc,show t+a.succ = t+1+a by omega]
    exact ((step.trans (burst mid many u v len .later _ _ _ _ _)).trans
      (ih (t+1) (block false ++ r))).mono (by omega)

end ATL.Complexity.ATSFlagScan.Burst
