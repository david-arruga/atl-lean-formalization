import ATL.Complexity.WordRegion

/-! A Boolean reduction over one linked row. One transition reads the
row head, a live occurrence reads its item, bit and link, and one
transition sees the null pointer. No short-circuit assumption is needed. -/
namespace ATL.Complexity.WordFold
open IndexMemory WordPath
inductive PC where
  | start (i : Nat)
  | test (j : Nat)
  | done

structure State where
  pc : PC
  bit : Bool

variable (r : Rows) {n : Nat} (f : Fin n → Bool) (all : Bool)
def combine (all a b : Bool) := if all then a && b else a || b

def tick (s : State) : State :=
  match s.pc with
  | .start i => ⟨.test (r.head i),all⟩
  | .test 0 => ⟨.done,s.bit⟩
  | .test (j+1) => ⟨.test (r.link (j+1)),
      combine all s.bit (CounterKernel.extend f (r.item (j+1)))⟩
  | .done => s

def legal (n B : Nat) (s : State) : Prop :=
  match s.pc with
  | .start i => i < n ∧ n ≤ B ∧ r.head i ≤ B
  | .test 0 | .done => True
  | .test (j+1) => j+1 ≤ B ∧ r.link (j+1) ≤ B ∧ r.item (j+1) < n ∧ n ≤ B

def machine : Machine State :=
  ⟨tick r f all,legal r n,fun s => match s.pc with | .done => true | _ => false⟩

def reduce (xs : List (Fin n)) := if all then xs.all f else xs.any f

theorem path {B b j : Nat} {xs : List (Fin n)} (h : Chain r b j xs)
    (room : n ≤ B) (cap : b ≤ B) (v : Bool) :
    Path (machine r f all) B ⟨.test j,v⟩ (xs.length+1)
      ⟨.done,combine all v (reduce f all xs)⟩ := by
  induction xs generalizing b j v with
  | nil =>
    rw [Chain] at h
    subst j
    rw [show combine all v (reduce f all []) = v by cases all <;> simp [combine,reduce]]
    exact .step rfl trivial (.refl _)
  | cons x xs ih =>
    rw [Chain] at h
    cases j with
    | zero => omega
    | succ j =>
      have l := limit h.2.2.2
      have e : CounterKernel.extend f (r.item (j+1)) = f x := by
        simp [h.2.2.1,CounterKernel.extend]
      have a : combine all v (reduce f all (x :: xs)) =
          combine all (combine all v (f x)) (reduce f all xs) := by
        cases all <;> simp [combine,reduce,Bool.and_assoc,Bool.or_assoc]
      rw [a,List.length_cons]
      refine .step rfl ?_ ?_
      · change j+1 ≤ B ∧ r.link (j+1) ≤ B ∧ r.item (j+1) < n ∧ n ≤ B
        omega
      · simp only [machine,tick,e]
        exact ih h.2.2.2 (by omega) _

def scan (E : Nat) (i : Fin n) :=
  (execute (machine r f all) (E+2) ⟨.start i.val,all⟩).bit

theorem row {E : Nat} {g : Fin n → List (Fin n)} (h : Represents r E g) (i : Fin n) :
    Path (machine r f all) (n+E) ⟨.start i.val,all⟩ ((g i).length+2)
      ⟨.done,reduce f all (g i)⟩ := by
  have l := limit (h i).2
  have p := path r f all (B := n+E) (h i).2 (by omega) (by omega) all
  rw [show combine all all (reduce f all (g i)) = reduce f all (g i) by
    cases all <;> simp [combine]] at p
  exact .step rfl ⟨i.isLt,by omega,Nat.le_trans l.1 (by omega)⟩ p

theorem value {E : Nat} {g : Fin n → List (Fin n)} (h : Represents r E g) (i : Fin n) :
    scan r f all E i = reduce f all (g i) := by
  have l := limit (h i).2
  rw [scan,stops (row r f all h i) rfl (by omega)]

end ATL.Complexity.WordFold
