import ATL.Encoding.RelationStackRound

/-! Run a data-dependent number of complete rounds. Only the unary
counter is consumed. The addressed pair remains available for lookup. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {Q R I J : Type}

def extendStage (D : Stage Q R I) : Stage Q R (I ⊕ J) where
  start := D.start
  input b := Sum.elim (D.input b) (fun _ => none)
  answer := D.answer
  rule p v :=
    let z := D.rule p (fun i => v (.inl i))
    (z.1,protect z.2)

theorem extended_transfer {D : Stage Q R I} {p s d q t} (h : Transfer D p s d q t)
    (f : Data J) : Transfer (extendStage D) p (joinData s f) d q (joinData t f) := by
  have heads (v : Data I) : (fun i => column (joinData v f) 0 (.inl i)) = column v 0 := rfl
  induction h with
  | exit live step =>
    rw [← protect_eq]
    refine Transfer.exit live ?_
    simp only [extendStage,heads,step]
  | @more _ _ _ r a _ _ live step _ ih =>
    refine Transfer.more (q := r) (a := protect a) live ?_ ?_
    · simp only [extendStage,heads,step]
    · rw [protect_eq]
      exact ih

abbrev IterLane := SweepLane ⊕ Fin 3

def registers (n : Nat) (u v : Word) : Data (Fin 3) := fun j =>
  match j.val with
  | 0 => Stack.unary n
  | 1 => u
  | _ => v

def decrement : Plan IterLane
  | .inl i => (some (.inl i),.keep)
  | .inr j => (some (.inr j),if j.val = 0 then .pop else .keep)

theorem dec_eq (s : Data SweepLane) (n : Nat) (u v : Word) :
    apply decrement (joinData s (registers (n+1) u v)) = joinData s (registers n u v) := by
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases e with rfl|rfl|rfl <;> rfl

def decStage (target : R) : Stage Unit R IterLane where
  start := ()
  input _ := blank
  answer _ := none
  rule _ _ := (.inr target,decrement)

def counted (back : Bool) :=
  let D := roundStage back ()
  splice (decStage D.start) (extendStage D)

def iterStage (back : Bool) (next : R) :=
  looping (counted back) (fun v => (v (.inr 0)).isSome) next

variable {q r p : Nat} (next : R) (back : Bool) (X : Table q p) (Y : Table r p)
  (u v : Word)

def iterData (n k : Nat) := joinData (roundData X Y (rounds X Y back k).reverse) (registers n u v)

def iterSteps (n : Nat) := n*(roundSteps back X Y+2)+1

theorem iter_run (n k : Nat) :
    let D := iterStage back next
    Transfer D D.start (iterData back X Y u v n k) (iterSteps back X Y n) next
      (iterData back X Y u v 0 (k+n)) := by
  induction n generalizing k with
  | zero => rw [iterSteps,Nat.zero_mul]; exact loop_exit (counted back) (fun v => (v (.inr 0)).isSome) next (s := iterData back X Y u v 0 k) rfl
  | succ n ih =>
    let D := roundStage back ()
    let s := roundData X Y (rounds X Y back k).reverse
    have d : Transfer (decStage D.start) () (joinData s (registers (n+1) u v))
        1 D.start (joinData s (registers n u v)) := by
      rw [← dec_eq s n u v]
      refine Transfer.exit (a := decrement) rfl rfl
    have g := extended_transfer (round_run () back X Y (rounds X Y back k).reverse)
      (registers n u v)
    have h := ih (k+1)
    rw [show k+1+n = k+n.succ by omega,iterData,VM.rounds,List.reverse_append] at h
    rw [show iterSteps back X Y (n+1) = 1+roundSteps back X Y+iterSteps back X Y n+1 by
      unfold iterSteps; rw [Nat.succ_mul]; omega]
    exact loop_step (counted back) (fun v => (v (.inr 0)).isSome) next rfl
      (splice_run _ _ d g) h

theorem iter_generated (i : Key q r) :
    let D := iterStage back next
    Transfer D D.start (joinData (roundData X Y (startBits X Y).reverse)
      (registers (q*r) (putHeader i.1.val []) (putHeader i.2.val [])))
      (iterSteps back X Y (q*r)) next
      (iterData back X Y (putHeader i.1.val []) (putHeader i.2.val []) 0 (q*r)) := by
  have g := iter_run next back X Y (putHeader i.1.val []) (putHeader i.2.val []) (q*r) 0
  rw [Nat.zero_add] at g
  exact g

theorem iter_bound (n N : Nat) (hq : q ≤ N) (hr : r ≤ N)
    (hx : ∀ i, VM.Fits (X.menu i) N) (hy : ∀ j, VM.Fits (Y.menu j) N) :
    2*iterSteps back X Y n ≤ n*(Sweep.budget N+(6*N+8)*N+6)+2 := by
  have h := round_bound back X Y N hq hr hx hy
  rw [iterSteps,Nat.mul_add,Nat.mul_left_comm 2 n]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 2

end ATL.Encoding.Listed.Relation.StackSweep
