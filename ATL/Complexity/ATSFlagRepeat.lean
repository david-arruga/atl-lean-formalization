import ATL.Complexity.ATSFlagAlgebra

/-! A variable number of copies of a variable word.
The word is supplied in reverse order and restored on every pass. -/
namespace ATL.Complexity.ATSRetained.Repeat
open Encoding ATSStack ATSPrintIndex

inductive Q | test | push | restore | done
instance : Listing Q where
  data := [.test,.push,.restore,.done]
  mem i := by cases i <;> simp

inductive K | n | src | temp | out
instance : Listing K where
  data := [.n,.src,.temp,.out]
  mem i := by cases i <;> simp

def act (q : Q) (n s t r : Op Bool) : Q × Edits K Bool :=
  (q,fun | .n => n | .src => s | .temp => t | .out => r)

def machine : Program Q K Bool where
  start := .test
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q x := match q with
    | .test => if (x .n).isSome then act .push .pop .stay .stay .stay
      else act .done .stay .stay .stay .stay
    | .push => match x .src with
      | some b => act .push .stay .pop (.push b) (.push b)
      | none => act .restore .stay .stay .stay .stay
    | .restore => match x .temp with
      | some b => act .restore .stay (.push b) .pop .stay
      | none => act .test .stay .stay .stay .stay
    | .done => act .done .stay .stay .stay .stay

def pos (q : Q) (n : Nat) (s t r : Word) : State Q K Bool :=
  ⟨q,fun | .n => unary n | .src => s | .temp => t | .out => r⟩

theorem push (n : Nat) (s t r : Word) :
    machine.Path (pos .push n s t r) (s.length+1)
      (pos .restore n [] (s.reverse ++ t) (s.reverse ++ r)) := by
  induction s generalizing t r with
  | nil => exact .step (congrArg (State.mk Q.restore) (by funext i; cases i <;> rfl))
  | cons b s ih =>
    have step : machine.Path (pos .push n (b::s) t r) 1 (pos .push n s (b::t) (b::r)) :=
      .step (congrArg (State.mk Q.push) (by funext i; cases i <;> rfl))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _ _)).mono (by omega)

theorem restore (n : Nat) (s t r : Word) :
    machine.Path (pos .restore n s t r) (t.length+1)
      (pos .test n (t.reverse ++ s) [] r) := by
  induction t generalizing s with
  | nil => exact .step (congrArg (State.mk Q.test) (by funext i; cases i <;> rfl))
  | cons b t ih =>
    have step : machine.Path (pos .restore n s (b::t) r) 1 (pos .restore n (b::s) t r) :=
      .step (congrArg (State.mk Q.restore) (by funext i; cases i <;> rfl))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

def copies (n : Nat) (x : Word) := (List.replicate n x).flatten

theorem runs (n : Nat) (x r : Word) :
    machine.Path (pos .test n x.reverse [] r) (n*(2*x.length+3)+1)
      (pos .done 0 x.reverse [] (copies n x ++ r)) := by
  induction n generalizing r with
  | zero =>
    rw [Nat.zero_mul]
    exact .step (congrArg (State.mk Q.done) (by funext i; cases i <;> rfl))
  | succ n ih =>
    have step : machine.Path (pos .test (n+1) x.reverse [] r) 1 (pos .push n x.reverse [] r) :=
      .step (congrArg (State.mk Q.push) (by funext i; cases i <;> rfl))
    have p := push n x.reverse [] r
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at p
    have q := restore n [] x (x ++ r)
    rw [List.append_nil] at q
    rw [copies,← List.replicate_append_replicate,List.flatten_append,List.append_assoc,
      Nat.succ_mul]
    simpa only [copies,List.replicate_one,List.flatten_singleton] using
      (((step.trans p).trans q).trans (ih _)).mono
        (show _ ≤ n*(2*x.length+3)+(2*x.length+3)+1 by omega)

def wire : K → Option (Unit ⊕ Unit)
  | .n => some (.inl ())
  | .src => some (.inr ())
  | _ => none

theorem bound (n m : Nat) : n*(2*m+3)+1 ≤ 3*(max n m+1)^2 := by
  let a := max n m
  have b := Nat.mul_le_mul (Nat.le_max_left n m)
    (show 2*m+3 ≤ 3*(a+1) by unfold a; omega)
  rw [Nat.mul_left_comm] at b
  rw [Nat.pow_two,Nat.succ_mul (max n m),Nat.mul_add 3]
  unfold a at b
  omega

end ATL.Complexity.ATSRetained.Repeat
