import ATL.Complexity.ATSFlagRepeat

/-! Unary multiplication and both verifier dimensions as stack programs. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex Repeat
variable {s k j : Nat} {f g : Word → Nat} {v : Word → Word}

theorem duplicate (a : Counts s k j f) (b : Writes s k j v) :
    Writes s k j (fun w => copies (f w) (v w)) := by
  apply binary a b.reverse machine wire .out 3 2
  intro w
  have eq : machine.enter wire (Sum.elim (single (fun w => unary (f w)) w)
      (single (fun w => (v w).reverse) w)) = pos .test (f w) (v w).reverse [] [] := by
    unfold Program.enter pos
    congr 1
    funext i
    cases i <;> rfl
  rw [eq,List.length_reverse,unary,List.length_replicate]
  exact ⟨_,(runs _ _ _).mono (bound _ _),rfl,List.append_nil _⟩

theorem product (a : Counts s k j f) (b : Counts s k j g) :
    Counts s k j (fun w => f w * g w) := by
  have h (n m : Nat) : copies n (unary m) = unary (n*m) := by
    unfold copies unary
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_append_replicate,
        Nat.succ_mul,Nat.add_comm m]
  simpa only [h] using duplicate a b

theorem witnessCount (s k j : Nat) : Counts s k j (fun w => (w.length+2)^k) :=
  (setup s k j).route (fun _ => some .witness)

theorem horizonCount (s k j : Nat) : Counts s k j (fun w => (w.length+2)^j) :=
  (setup s k j).route (fun _ => some .horizon)

end ATL.Complexity.ATSRetained
