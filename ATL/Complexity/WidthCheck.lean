import ATL.Complexity.WidthEntry

/-! A complete polynomial-time check of the available start-field length.
The numeric range of the index requires a separate check. -/
namespace ATL.Complexity.WidthCheck
open Encoding Block TickPath DecisionLink DecisionSeq WidthEntry WidthLoop WidthReturn
open GameHeaders

variable {k p q : Positive} {u w : Word}

abbrev scanner := follow WidthControl.machine cleanup
def limit (n : Nat) := n+4+(n+1)*budget n

theorem prepare (k p q : Positive) (u w : Word) (len : u.length = indexWidth q.val) :
    let s := Machine.initialTape (a := 3) (bits k p q (u ++ w))
    let n := (bits k p q (u ++ w)).length
    ∃ t ≤ n+4+u.length*budget n, Path WidthControl.machine
      ⟨WidthControl.machine.start,consumed k p q,s⟩ t (done (prior k p) (q.val-1) u w) := by
  let n := (bits k p q (u ++ w)).length
  have cap : q.val-1 + u.length ≤ n := by
    unfold n
    rw [length,List.length_append]
    unfold consumed
    omega
  obtain ⟨t,le,path⟩ := WidthLoop.success (prior k p) (plain (q.val-1)) [] u w n
    (by rw [width,len]) (by simpa [plain] using cap)
  have both := join (enter ..) path
  rw [initial_view,List.nil_append,show (plain (q.val-1)).length = q.val-1 by simp [plain]] at both
  exact ⟨_,Nat.add_le_add (by omega) le,both⟩

theorem enough (k p q : Positive) (u w : Word) (len : u.length = indexWidth q.val) :
    let s := Machine.initialTape (a := 3) (bits k p q (u ++ w))
    ∃ t ≤ limit (bits k p q (u ++ w)).length,
      Call scanner (consumed k p q) s t true ((consumed k p q : Int)+u.length) s := by
  obtain ⟨t,le,path⟩ := prepare k p q u w len
  have rest := untag (WidthPass.zero :: WidthPass.bank (prior k p) (plain (q.val-1))) u w
  rw [finish_view] at rest
  refine ⟨t+(u.length+1),?_,pass (M := WidthControl.machine) (N := cleanup)
    (j := (done (prior k p) (q.val-1) u w).head)
    (v := (done (prior k p) (q.val-1) u w).tape) ⟨14,path,rfl⟩ ⟨15,rest,rfl⟩⟩
  have room : u.length ≤ (bits k p q (u ++ w)).length := by rw [length,List.length_append]; omega
  have grow := Nat.mul_le_mul_right (budget (bits k p q (u ++ w)).length) room
  rw [limit,Nat.succ_mul]
  unfold budget at *
  omega

theorem prepare_short (k p q : Positive) (w : Word) (lt : w.length < indexWidth q.val) :
    ∃ t ≤ limit (bits k p q w).length, ∃ j s,
      Call WidthControl.machine (consumed k p q) (Machine.initialTape (bits k p q w)) t false j s := by
  let n := (bits k p q w).length
  have cap : q.val-1 + w.length ≤ n := by
    unfold n
    rw [length]
    unfold consumed
    omega
  obtain ⟨t,le,⟨label,j,s⟩,path,last⟩ := WidthLoop.failure (prior k p) (plain (q.val-1)) [] w n
    (by rw [width]; exact lt) (by simp [plain]; omega)
  have both := join (enter ..) path
  rw [initial_view] at both
  exact ⟨q.val-1+4+t,Nat.add_le_add (by omega) (Nat.le_trans le
    (Nat.mul_le_mul_right _ (by omega))),j,s,⟨label,both,last⟩⟩

theorem short (k p q : Positive) (w : Word) (lt : w.length < indexWidth q.val) :
    ∃ t ≤ limit (bits k p q w).length, ∃ j s,
      Call scanner (consumed k p q) (Machine.initialTape (bits k p q w)) t false j s := by
  obtain ⟨t,le,j,s,run⟩ := prepare_short k p q w lt
  exact ⟨t,le,j,s,fail cleanup run⟩

def check : Word → Bool := fun w =>
  ((positive.read w).bind fun x =>
    (positive.read x.2).bind fun y =>
      (positive.read y.2).map fun z => decide (indexWidth z.1.val ≤ z.2.length)).getD false

theorem on_fields (k p q : Positive) (w : Word) :
    check (bits k p q w) = decide (indexWidth q.val ≤ w.length) := by
  simp [check,GameHeaders.bits,roundTrip]

theorem on_bad (w : Word) (bad : HeaderSequence.read 3 w = none) : check w = false := by
  have eq : HeaderSequence.read 3 w =
      (positive.read w).bind fun x => (positive.read x.2).bind fun y =>
        (positive.read y.2).map Prod.snd := by
    have aux (z : Option (Positive × Word)) : z.bind (fun a => some a.2) = z.map Prod.snd := by cases z <;> rfl
    simp only [HeaderSequence.read,bind,aux]
  rw [eq] at bad
  unfold check
  cases h : positive.read w with
  | none => rfl
  | some x =>
    rw [h] at bad
    simp only [Option.bind_some] at bad ⊢
    cases g : positive.read x.2 with
    | none => rfl
    | some y =>
      rw [g,Option.bind_some,Option.map_eq_none_iff] at bad
      simp [bad]

abbrev machine := follow (GameHeaders.machine 3) scanner

theorem first_halt (w : Word) :
    ∃ t ≤ w.length+1+limit w.length, machine.FirstHalt w t (check w) := by
  cases h : HeaderSequence.read 3 w with
  | none =>
    obtain ⟨t,le,halt,_⟩ := early scanner h
    rw [on_bad w h]
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),halt⟩
  | some r =>
    obtain ⟨k,p,q,rfl⟩ := exact_read.mp h
    rw [on_fields]
    have eq := length k p q r
    by_cases ok : indexWidth q.val ≤ r.length
    · obtain ⟨t,le,run⟩ := enough k p q (r.take (indexWidth q.val)) (r.drop (indexWidth q.val))
        (by simp [Nat.min_eq_left ok])
      rw [List.take_append_drop] at le run
      rw [decide_eq_true ok]
      exact ⟨consumed k p q+t,Nat.add_le_add (by omega) le,(linked scanner run).1⟩
    · obtain ⟨t,le,_,_,run⟩ := short k p q r (by omega)
      rw [decide_eq_false ok]
      exact ⟨consumed k p q+t,Nat.add_le_add (by omega) le,(linked scanner run).1⟩

theorem quadratic (n : Nat) : n+1+limit n ≤ 8*(n+2)^2 := by
  unfold limit budget
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,
    Nat.mul_left_comm n 4]
  omega

theorem inP : InP (fun w => check w = true) := by
  apply InP.of_bound (T := fun n => n+1+limit n) _ 8 2 quadratic
  refine ⟨_,_,machine,fun w => ?_⟩
  obtain ⟨t,le,halt⟩ := first_halt w
  exact ⟨t,le,_,halt,Iff.rfl⟩

theorem necessary (x : GameInput) : check (encodeGame x) = true := by
  rw [show encodeGame x = bits x.players x.atoms x.states (suffixWord x) from rfl,on_fields]
  simp [suffixWord,index,putIndex_length]

theorem rejection (w : Word) (bad : check w = false) : modelCheck w = false := by
  cases h : modelCheck w with
  | false => rfl
  | true =>
    obtain ⟨x,rfl,_⟩ := (modelCheck_iff w).mp h
    rw [necessary] at bad
    contradiction

end ATL.Complexity.WidthCheck
