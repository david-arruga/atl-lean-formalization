import ATL.Complexity.ATSPrintVisit

/-! Quadratic action traversal with exact stream output, arbitrary
input remainder and arbitrary incoming output. The scratch stacks
start and finish empty, so this program can be invoked repeatedly. -/
namespace ATL.Complexity.ATSPrintVisit
open Encoding ATSStack ATSPrintIndex

abbrev Point := State Control Track Bool

def pos (q : Control) (s r : Word) (i j : Nat) : Point :=
  ⟨q,fun | .src => s | .out => r | .ordinal => unary i | .temp => unary j⟩

theorem single {x y : Point} (c : (program.tick x).control = y.control)
    (s : ∀ i, (program.tick x).stacks i = y.stacks i) : program.Path x 1 y := by
  apply Program.Path.step
  generalize program.tick x = a at *
  cases a; cases y
  exact State.mk.injEq .. |>.mpr ⟨c,funext s⟩

theorem marks (n : Nat) (r : Word) :
    unary (n+1) ++ r = unary n ++ (true :: r) := by
  unfold unary
  rw [← List.replicate_append_replicate,List.append_assoc]
  rfl

theorem increment (n : Nat) (h : n < 16) (s r : Word) (i : Nat) :
    program.Path (pos (.burst .ordinal ⟨n,h⟩) s r i 0) (n+1)
      (pos .tag s r (i+(n+1)) 0) := by
  induction n generalizing i with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ n ih =>
    have step : program.Path (pos (.burst .ordinal ⟨n+1,h⟩) s r i 0) 1
        (pos (.burst .ordinal ⟨n,by omega⟩) s r (i+1) 0) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show i+(n.succ+1) = i+1+(n+1) by omega]
    exact (step.trans (ih (by omega) _)).mono (by omega)

theorem suffix (t : Target) (ne : t ≠ .ordinal) (n : Nat) (h : n < 16)
    (s r : Word) (i : Nat) :
    program.Path (pos (.burst t ⟨n,h⟩) s r i 0) (n+1)
      (pos (next t) s (unary (n+1) ++ r) i 0) := by
  induction n generalizing r with
  | zero =>
    cases t with
    | ordinal => contradiction
    | _ => exact single rfl (by intro k; cases k <;> rfl)
  | succ n ih =>
    have step : program.Path (pos (.burst t ⟨n+1,h⟩) s r i 0) 1
        (pos (.burst t ⟨n,by omega⟩) s (true::r) i 0) := by
      cases t with
      | ordinal => contradiction
      | _ => exact single rfl (by intro k; cases k <;> rfl)
    rw [marks (n+1)]
    exact (step.trans (ih (by omega) _)).mono (by omega)

theorem send (s r : Word) (i j : Nat) :
    program.Path (pos .send s r i j) (i+1)
      (pos .back s (false :: (unary i ++ r)) 0 (i+j)) := by
  induction i generalizing r j with
  | zero =>
    rw [Nat.zero_add j]
    exact single rfl (by intro k; cases k <;> rfl)
  | succ i ih =>
    have step : program.Path (pos .send s r (i+1) j) 1 (pos .send s (true::r) i (j+1)) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [marks i,show i.succ+j = i+(j+1) by omega]
    exact (step.trans (ih _ _)).mono (by omega)

theorem back (s r : Word) (i j : Nat) :
    program.Path (pos .back s r i j) (j+1)
      (pos (.burst .address 6) s r (i+j) 0) := by
  induction j generalizing i with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ j ih =>
    have step : program.Path (pos .back s r i (j+1)) 1 (pos .back s r (i+1) j) :=
      single rfl (by intro k; cases k <;> rfl)
    rw [show i+j.succ = i+1+j by omega]
    exact (step.trans (ih _)).mono (by omega)

theorem wipe (s r : Word) (i : Nat) :
    program.Path (pos .wipe s r i 0) (i+1)
      (pos (.burst .action 2) s (false::r) 0 0) := by
  induction i with
  | zero => exact single rfl (by intro k; cases k <;> rfl)
  | succ i ih =>
    have step : program.Path (pos .wipe s r (i+1) 0) 1 (pos .wipe s r i 0) :=
      single rfl (by intro k; cases k <;> rfl)
    exact (step.trans ih).mono (by omega)

theorem emit (s r : Word) (i : Nat) :
    program.Path (pos .send s r (16*i) 0) (32*i+9)
      (pos advance s ((Flat.emit i).reverse ++ r) (16*i) 0) := by
  have b := back s (false :: (unary (16*i) ++ r)) 0 (16*i)
  rw [Nat.zero_add] at b
  have h := ((send s r (16*i) 0).trans b).trans
    (suffix .address (by decide) 6 (by decide) s _ (16*i))
  rw [Flat.emit,Flat.lastAddress,List.reverse_append,List.reverse_cons]
  simp only [unary,List.reverse_replicate,List.append_assoc,List.singleton_append]
  exact h.mono (by omega)

theorem candidate (a : Bool) (s r : Word) (i : Nat) :
    program.Path (pos .tag (true::a::s) r (16*i) 0) (32*i+27)
      (pos .tag s ((if a then Flat.emit i else []).reverse ++ r) (16*(i+1)) 0) := by
  have read : program.Path (pos .tag (true::a::s) r (16*i) 0) 1
      (pos .flag (a::s) r (16*i) 0) := single rfl (by intro k; cases k <;> rfl)
  rw [Nat.mul_succ]
  cases a with
  | false =>
    have step : program.Path (pos .flag (false::s) r (16*i) 0) 1
        (pos advance s r (16*i) 0) := single rfl (by intro k; cases k <;> rfl)
    exact ((read.trans step).trans (increment 15 (by decide) _ _ _)).mono (by omega)
  | true =>
    have step : program.Path (pos .flag (true::s) r (16*i) 0) 1
        (pos .send s r (16*i) 0) := single rfl (by intro k; cases k <;> rfl)
    exact (((read.trans step).trans (emit s r i)).trans
      (increment 15 (by decide) _ _ _)).mono (by omega)

theorem terminate (s r : Word) (i : Nat) :
    program.Path (pos .tag (false::s) r (16*i) 0) (16*i+5)
      (pos .done s (Flat.lastAction.reverse ++ r) 0 0) := by
  have start : program.Path (pos .tag (false::s) r (16*i) 0) 1
      (pos .wipe s r (16*i) 0) := single rfl (by intro k; cases k <;> rfl)
  have h := ((start.trans (wipe s r (16*i))).trans
    (suffix .action (by decide) 2 (by decide) s _ 0))
  rw [Flat.lastAction,List.reverse_cons]
  simp only [unary,List.reverse_replicate,List.append_assoc,List.singleton_append]
  exact h.mono (by omega)

theorem visit (xs s r : Word) (i : Nat) :
    program.Path (pos .tag (input xs ++ s) r (16*i) 0)
      ((xs.length+1)*(32*(i+xs.length)+27))
      (pos .done s ((Flat.visit id xs i ++ Flat.lastAction).reverse ++ r) 0 0) := by
  induction xs generalizing i r with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.add_zero,Nat.one_mul]
    exact (terminate s r i).mono (by omega)
  | cons a xs ih =>
    have h := (candidate a (input xs ++ s) r i).trans
      (ih ((if a then Flat.emit i else []).reverse ++ r) (i+1))
    rw [Flat.visit_cons,List.append_assoc,List.reverse_append,List.append_assoc,
      List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega,
      Nat.succ_mul (xs.length+1)]
    exact h.mono (by omega)

theorem empty (q : Control) (s r : Word) : pos q s r 0 0 = ⟨q,stacks s r⟩ := by
  apply congrArg (State.mk _)
  funext k
  cases k <;> rfl

theorem path (xs s r : Word) :
    program.Path ⟨program.start,stacks (input xs ++ s) r⟩ (64*(xs.length+1)^2)
      ⟨.done,stacks s ((output xs).reverse ++ r)⟩ := by
  have h := visit xs s r 0
  rw [Nat.mul_zero,empty,empty,Nat.zero_add] at h
  refine h.mono ?_
  rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm 64]
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

end ATL.Complexity.ATSPrintVisit
