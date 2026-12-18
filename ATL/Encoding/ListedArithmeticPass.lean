import ATL.Encoding.ListedIndexCells

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

open Local

/-- Instrumented evaluation of the accumulator. The two counters refer
to doubling and adding a bit, including an addition of zero. -/
def steps : Word → Acc → Acc × Nat × Nat
  | [], x => (x,0,0)
  | b :: u, x =>
    let t := steps u (push x b)
    (t.1,t.2.1+1,t.2.2+1)

theorem steps_eq (u : Word) (x : Acc) :
    steps u x = (u.foldl push x,u.length,u.length) := by
  induction u generalizing x <;> simp [steps, *]

/-- Instrument the parity and halving operations used to prepare the limit. -/
def prepSteps : Nat → Nat → Word × Nat × Nat
  | 0, _ => ([],0,0)
  | n+1, m =>
    let t := prepSteps n (m/2)
    ((m%2 == 1) :: t.1,t.2.1+1,t.2.2+1)

theorem prep_eq (n m : Nat) : prepSteps n m = (prepare n m,n,n) := by
  induction n generalizing m <;> simp [prepSteps,prepare, *]

structure Counts where
  shifts : Nat
  additions : Nat
  halves : Nat
  parities : Nat
  comparisons : Nat
  deriving Repr, DecidableEq

def uniform (n : Nat) : Counts := ⟨n,n,n,n,n⟩

def observe (q : Nat) (u : Word) : Bool × Counts :=
  let a := steps u start
  let t := prepSteps (indexWidth q) (q-1)
  let c := compareDigits a.1.digits t.1 true
  (c.1 && decide (q ≠ 0),⟨a.2.1,a.2.2,t.2.1,t.2.2,c.2⟩)

theorem observe_eq (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    observe q u = ((finishCopy q u len).isSome,uniform (indexWidth q)) := by
  simp only [observe,steps_eq,prep_eq,finishCopy]
  change ((check q (accumulate u)).1 && decide (q ≠ 0),
    Counts.mk u.length u.length (indexWidth q) (indexWidth q)
      (check q (accumulate u)).2) = _
  rw [check_cost _ _ len]
  split
  · rename_i h; simp [h.1,h.2,uniform,len]
  · rename_i h
    simp [uniform,len]
    exact fun e => Classical.byContradiction fun ne => h ⟨e,ne⟩

def observeField (q : Nat) (w : Word) : Bool × Counts :=
  match (cut (indexWidth q) w).out.1 with
  | none => (false,uniform 0)
  | some (u,_) => observe q u

theorem field_eq (q : Nat) (w : Word) :
    observeField q w = ((readIndex q w).isSome,uniform (idx q w).work.indexCells) := by
  rw [← read_eq,index_cells]
  unfold observeField read
  split
  · rename_i h
    have short : ¬ indexWidth q ≤ w.length := by
      intro e
      simp [cut_spec,e] at h
    rw [if_neg short]
    split <;> simp_all
  · rename_i u r h
    have le : indexWidth q ≤ w.length := by
      apply Classical.byContradiction
      intro e
      simp [cut_spec,e] at h
    rw [observe_eq q u (cut_size _ _ _ _ h)]
    split
    · rename_i e; rw [h] at e; contradiction
    · rename_i a b e; rw [h] at e; cases e; simp [le]

theorem full_cost (q : Nat) (w : Word) (le : indexWidth q ≤ w.length) :
    (observeField q w).2 = uniform (indexWidth q) := by
  rw [field_eq,index_cells,if_pos le]

theorem short_cost (q : Nat) (w : Word) (lt : w.length < indexWidth q) :
    observeField q w = (false,uniform 0) := by
  simp [observeField,cut_spec,Nat.not_le.mpr lt]

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
