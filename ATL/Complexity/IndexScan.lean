import ATL.Complexity.IndexPasses

/-! A linked row enumerator. The reversed output is a trace of emit
instructions, never read by the control. Each link strictly decreases. -/
namespace ATL.Complexity.IndexScan
open IndexMemory WordPath

inductive PC where
  | start (i : Nat)
  | openRow (i : Nat)
  | test (j : Nat)
  | item (j : Nat)
  | emit (j v : Nat)
  | link (j : Nat)
  | done

structure State where
  pc : PC
  degree : Nat
  trace : List Nat

variable (r : Rows)
def tick (s : State) : State :=
  match s.pc with
  | .start i => ⟨.openRow i,r.degree i,s.trace⟩
  | .openRow i => ⟨.test (r.head i),s.degree,s.trace⟩
  | .test 0 => ⟨.done,s.degree,s.trace⟩
  | .test (j+1) => ⟨.item (j+1),s.degree,s.trace⟩
  | .item j => ⟨.emit j (r.item j),s.degree,s.trace⟩
  | .emit j v => ⟨.link j,s.degree,v :: s.trace⟩
  | .link j => ⟨.test (r.link j),s.degree,s.trace⟩
  | .done => s

def legal (B : Nat) (s : State) : Prop :=
  match s.pc with
  | .start i => i ≤ B ∧ r.degree i ≤ B
  | .openRow i => i ≤ B ∧ r.head i ≤ B
  | .test j => j ≤ B
  | .item j => j ≤ B ∧ r.item j ≤ B
  | .emit _ v => v ≤ B
  | .link j => j ≤ B ∧ r.link j ≤ B
  | .done => True

def machine : Machine State :=
  ⟨tick r,legal r,fun s => match s.pc with | .done => true | _ => false⟩

variable {n : Nat} (B : Nat)
theorem follow (b j : Nat) (xs : List (Fin n)) (c : Chain r b j xs)
    (room : n ≤ B) (cap : b ≤ B) (d : Nat) (z : List Nat) :
    Path (machine r) B ⟨.test j,d,z⟩ (4*xs.length+1)
      ⟨.done,d,(xs.map Fin.val).reverse ++ z⟩ := by
  induction xs generalizing b j z with
  | nil =>
    rw [Chain] at c
    subst j
    exact .step rfl (Nat.zero_le B) (.refl _)
  | cons x xs ih =>
    rw [Chain] at c
    cases j with
    | zero => omega
    | succ j =>
      have f := limit c.2.2.2
      have u : j+1 ≤ B := by omega
      have v : r.item (j+1) ≤ B := by omega
      rw [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        show 4*(xs.length+1)+1 = 4*xs.length+1+1+1+1+1 by omega,← c.2.2.1]
      exact .step rfl u (.step rfl ⟨u,v⟩ (.step rfl v (.step rfl ⟨u,by
        change r.link (j+1) ≤ B; omega⟩ (ih _ _ c.2.2.2 (by omega) _))))

theorem row {b : Nat} {f : Fin n → List (Fin n)} (h : Represents r b f)
    (room : n ≤ B) (cap : b ≤ B) (i : Fin n) (z : List Nat) :
    Path (machine r) B ⟨.start i.val,0,z⟩ (4*(f i).length+3)
      ⟨.done,(f i).length,((f i).map Fin.val).reverse ++ z⟩ := by
  obtain ⟨d,c⟩ := h i
  have e := limit c
  have l : i.val ≤ B := by omega
  have u : r.degree i.val ≤ B := by omega
  have v : r.head i.val ≤ B := by omega
  rw [← d]
  have p := follow r B _ _ _ c room cap (r.degree i.val) z
  rw [← d] at p
  exact .step rfl ⟨l,u⟩ (.step rfl ⟨l,v⟩ p)

end ATL.Complexity.IndexScan
