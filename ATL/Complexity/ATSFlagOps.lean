import ATL.Complexity.ATSFlagRange

/-! Elementary operations available inside arbitrarily nested loops.
All operands may depend on every current loop variable. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack ATSPrintIndex
variable {X : Type} {C : Context X} {n m : X → Nat} {u v : X → Word}

theorem append (a : Emit C u) (b : Emit C v) :
    Emit C (fun x => u x ++ v x) := by
  apply ((reverse a).pair b).pass turn joinWire true 1 1
  intro x l f
  have eq : turn.enter joinWire (Sum.elim (fun _ : Unit => (u x).reverse)
      (fun _ : Unit => v x)) = reverseState false (u x).reverse (v x) := by
    unfold Program.enter reverseState
    congr 1
    funext i
    cases i <;> rfl
  dsimp only
  rw [eq,Nat.one_mul,Nat.pow_one]
  refine ⟨_,(turnPath _ _).mono (Nat.succ_le_succ (f (.inl ()))),rfl,?_⟩
  change (u x).reverse.reverse ++ v x = _
  rw [List.reverse_reverse]

theorem letter (C : Context X) (b : Bool) : Bit C (fun _ => b) := by
  apply (input C none).bind (e:=0) (bitProgram b) (fun _ => none) some
  intro w
  rw [Nat.pow_zero]
  exact ⟨_,.step rfl,rfl,rfl⟩

theorem fixed (C : Context X) (xs : Word) : Emit C (fun _ => xs) := by
  induction xs with
  | nil => exact input C none
  | cons b xs ih => exact append (letter C b) ih

theorem constant (C : Context X) (c : Nat) : Num C (fun _ => c) :=
  fixed C (unary c)

theorem plus (a : Num C n) (b : Num C m) : Num C (fun x => n x + m x) := by
  simpa only [Num,unary,List.replicate_append_replicate] using append a b

theorem product (a : Num C n) (b : Num C m) : Num C (fun x => n x * m x) := by
  apply (a.pair (reverse b)).pass Repeat.machine Repeat.wire .out 3 2
  intro x l fit
  have eq : Repeat.machine.enter Repeat.wire (Sum.elim (fun _ : Unit => unary (n x))
      (fun _ : Unit => (unary (m x)).reverse)) =
      Repeat.pos .test (n x) (unary (m x)).reverse [] [] := by
    unfold Program.enter Repeat.pos
    congr 1
    funext i
    cases i <;> rfl
  dsimp only
  rw [eq]
  refine ⟨_,(Repeat.runs _ _ _).mono ?_,rfl,?_⟩
  · have h : n x ≤ l := by
      have u : (unary (n x)).length ≤ l := fit (.inl ())
      simpa only [unary,List.length_replicate] using u
    have g : (unary (m x)).reverse.length ≤ l := fit (.inr ())
    rw [List.length_reverse] at g
    apply Nat.le_trans (Repeat.bound _ _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.max_le.mpr ⟨h,g⟩)) _)
  · change Repeat.copies (n x) (unary (m x)) ++ [] = _
    rw [List.append_nil,Repeat.copies]
    unfold unary
    generalize n x = i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_append_replicate,
        Nat.succ_mul,Nat.add_comm (m x)]

theorem static {A : Type} (xs : List A) {f : X → A → Word}
    (h : ∀ i, Emit C (fun x => f x i)) : Emit C (fun x => xs.flatMap (f x)) := by
  induction xs with
  | nil => exact fixed C []
  | cons i xs ih => exact append (h i) ih

end ATL.Complexity.ATSRetained.Family
