import ATL.Satisfiability.TreeProjection

/-! Eager logical probes. One probe tests an active row, checks the
support of a proposed relation, or tests a direction against a shared
table. These do not all have the same implementation cost. -/
namespace ATL.AlternatingTree
structure Bill (X : Type) where
  out : X
  probes : Nat

namespace Bill
variable {X Y : Type}
def bind (x : Bill X) (f : X → Bill Y) : Bill Y :=
  let y := f x.out
  ⟨y.out,x.probes + y.probes⟩

def scan (f : X → Bill Y) : List X → Bill (List Y)
  | [] => ⟨[],0⟩
  | x :: l =>
    let a := f x
    let b := scan f l
    ⟨a.out :: b.out,a.probes + b.probes⟩

def probe (f : X → Bool) (x : X) : Bill Bool := ⟨f x,1⟩

theorem scan_out (f : X → Bill Y) (l : List X) :
    (scan f l).out = l.map (fun x => (f x).out) := by
  induction l <;> simp [scan, *]

theorem scan_le (f : X → Bill Y) (l : List X) (m : Nat) (h : ∀ x ∈ l, (f x).probes ≤ m) :
    (scan f l).probes ≤ l.length * m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y b => h y (.tail _ b)))

theorem probe_count (f : X → Bool) (l : List X) :
    (scan (probe f) l).probes = l.length := by
  induction l <;> simp [scan,probe,Nat.add_comm, *]

def collect (l : List X) (f : X → Bill Bool) : Bill (List X) :=
  let a := scan (fun x => let b := f x; (⟨if b.out then some x else none,b.probes⟩ : Bill (Option X))) l
  ⟨a.out.filterMap id,a.probes⟩

theorem collect_out (l : List X) (f : X → Bill Bool) :
    (collect l f).out = l.filter (fun x => (f x).out) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold collect at *
    cases h : (f x).out <;> simp only [scan,List.filterMap_cons,List.filter_cons,h,id,
      Bool.false_eq_true,if_false,if_true] <;> simp_all

theorem collect_le (l : List X) (f : X → Bill Bool) (m : Nat)
    (h : ∀ x ∈ l, (f x).probes ≤ m) : (collect l f).probes ≤ l.length * m :=
  scan_le (fun x => let b := f x; (⟨if b.out then some x else none,b.probes⟩ : Bill (Option X))) l m h

end Bill
namespace Data
open Bill
variable {Q L : Type} {d : Nat} [DecidableEq Q] (D : Data L Q d)

def inspect (ys : List (Cell Q)) (c : Cell Q) (z : L × Table Q d) : Bill Bool :=
  let a := scan (probe (fun q => D.test q z.1 z.2)) c.onSet
  let b := probe (fun t : Table Q d => t.all fun u =>
    c.onSet.contains u.1 && D.states.contains u.2.2) z.2
  let j := scan (probe (fun i => member ys (D.sendB c z.2 i))) (List.finRange d)
  ⟨(a.out.all id && b.out) && j.out.all id,a.probes + b.probes + j.probes⟩

theorem inspect_out (ys : List (Cell Q)) (c : Cell Q) (z : L × Table Q d) :
    (D.inspect ys c z).out = (D.legalB c z.1 z.2 &&
      (List.finRange d).all fun i => member ys (D.sendB c z.2 i)) := by
  simp [inspect,legalB,scan_out,probe,List.all_map,Function.comp_def]

theorem inspect_count (ys : List (Cell Q)) (c : Cell Q) (z : L × Table Q d) :
    (D.inspect ys c z).probes = c.onSet.length + 1 + d := by
  simp only [inspect,probe_count,List.length_finRange,probe]

def trial (ys : List (Cell Q)) (c : Cell Q) : Bill Bool :=
  let a := scan (D.inspect ys c) (choices D.states D.alphabet d)
  ⟨a.out.any id,a.probes⟩

theorem trial_out (ys : List (Cell Q)) (c : Cell Q) :
    (D.trial ys c).out = D.preB ys c := by
  simp [trial,scan_out,preB,inspect_out,List.any_map,Function.comp_def]

def perCell (h l d : Nat) := (l * 2 ^ (h * (d * h))) * (h + 1 + d)

theorem trial_le (ys : List (Cell Q)) (c : Cell Q) (m : c ∈ D.domain) :
    (D.trial ys c).probes ≤ perCell D.states.length D.alphabet.length d := by
  have b := (Cell.size D.states c (List.mem_filter.mp m).1).1
  unfold perCell
  rw [← choice_count]
  exact scan_le (D.inspect ys c) _ _ (by intro z _; rw [inspect_count]; omega)

end Data
end ATL.AlternatingTree
