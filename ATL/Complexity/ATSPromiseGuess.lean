import ATL.Complexity.ATSPromiseTest

/-! A total positional reader. A missing block yields zero and an
unterminated block yields its initial run length. Acceptance will
also compare the complete input with its canonical re-encoding. -/
namespace ATL.Complexity.ATSPromise.Guess
open Encoding Listed.Certificate ATSStack ATSRetained.Family
open ATSPrintIndex (unary)

def value : Word → Nat → Nat
  | [], _ => 0
  | true::w, 0 => value w 0 + 1
  | false::_, 0 => 0
  | true::w, i+1 => value w (i+1)
  | false::w, i+1 => value w i

theorem block (w : Word) (n i : Nat) :
    value (unary n ++ false::w) i = if i = 0 then n else value w (i-1) := by
  induction n with
  | zero => cases i <;> rfl
  | succ n ih =>
    rw [unary,List.replicate_succ,List.cons_append]
    cases i <;> simp [value,unary] at * <;> exact ih

theorem exactRead (xs : List Nat) (i : Fin xs.length) : value (bits xs) i.val = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons n xs ih =>
    change value (unary n ++ false :: bits xs) i.val = _
    rw [block]
    obtain ⟨j,h⟩ := i
    cases j with
    | zero => rfl
    | succ j => exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem invert {k : Nat} (f : Fin k → Nat) (i : Fin k) :
    value (bits (pack f)) i.val = f i := by
  have e := exactRead (pack f) ⟨i.val,by simp [pack]⟩
  simpa [pack] using e

open Access (K)
def machine : Program Bool K Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ c :=
    match c .src with
    | none => (true,fun _ => .stay)
    | some b =>
      if (c .offset).isSome then
        (false,fun | .src => .pop | .offset => if b then .stay else .pop | _ => .stay)
      else if b then (false,fun | .src => .pop | .out => .push true | _ => .stay)
      else (true,fun _ => .stay)

def pos (w : Word) (i n : Nat) : State Bool K Bool :=
  ⟨false,fun | .src => w | .offset => unary i | .out => unary n⟩

theorem path (w : Word) (i n : Nat) :
    ∃ y, machine.Path (pos w i n) (w.length+1) y ∧
      machine.answer y.control = some true ∧ y.stacks .out = unary (n+value w i) := by
  induction w generalizing i n with
  | nil => exact ⟨_,.step rfl,rfl,by rw [value,Nat.add_zero]; rfl⟩
  | cons b w ih =>
    cases b <;> cases i with
    | zero =>
      first
      | exact ⟨_,(Program.Path.step rfl).mono (by omega),rfl,by rw [value,Nat.add_zero]; rfl⟩
      | have t : machine.Path (pos (true::w) 0 n) 1 (pos w 0 (n+1)) :=
          .step (congrArg (State.mk false) (by funext i; cases i <;> rfl))
        obtain ⟨y,h,d,e⟩ := ih 0 (n+1)
        exact ⟨y,(t.trans h).mono (by simp; omega),d,by rw [e,value]; congr 1; omega⟩
    | succ i =>
      first
      | have t : machine.Path (pos (false::w) (i+1) n) 1 (pos w i n) :=
          .step (congrArg (State.mk false) (by funext j; cases j <;> rfl))
        obtain ⟨y,h,d,e⟩ := ih i n
        exact ⟨y,(t.trans h).mono (by simp; omega),d,by rw [value]; exact e⟩
      | have t : machine.Path (pos (true::w) (i+1) n) 1 (pos w (i+1) n) :=
          .step (congrArg (State.mk false) (by funext j; cases j <;> rfl))
        obtain ⟨y,h,d,e⟩ := ih (i+1) n
        exact ⟨y,(t.trans h).mono (by simp; omega),d,by rw [value]; exact e⟩

theorem read {X : Type} {C : Context X} {w : X → Word} {i : X → Nat}
    (a : Emit C w) (b : Num C i) : Num C (fun x => value (w x) (i x)) := by
  apply (a.pair b).pass machine Access.wire .out 1 1
  intro x l fit
  have e : machine.enter Access.wire (Sum.elim (fun _ : Unit => w x) (fun _ : Unit => unary (i x))) =
      pos (w x) (i x) 0 := by
    unfold Program.enter pos
    congr 1
    funext j
    cases j <;> rfl
  obtain ⟨y,t,d,r⟩ := path (w x) (i x) 0
  rw [Nat.zero_add] at r
  rw [e,Nat.one_mul,Nat.pow_one]
  exact ⟨y,t.mono (Nat.succ_le_succ (fit (.inl ()))),d,r⟩

end ATL.Complexity.ATSPromise.Guess
