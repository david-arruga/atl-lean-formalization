import ATL.Complexity.PendingStack

/-! A fixed number of indexed operations per transition. Each tick
executes one straight-line branch of this specific program. These are
blocks, not single reads. No transition traverses a list or vector. -/
namespace ATL.Complexity.CounterKernel
open IndexMemory IndexBuild PendingStack WordPath

inductive PC where
  | init (remaining : Nat)
  | pop (size : Nat)
  | sendRow (ptr slot size : Nat)
  | done

structure State where
  pc : PC
  w : Work

def extend {n : Nat} (f : Fin n → Bool) (x : Nat) :=
  if h : x < n then f ⟨x,h⟩ else false

def declare (w : Work) (u : Nat) : Work := {w with seen := put w.seen u 1}

variable (g : Store) {n : Nat} (o t : Fin n → Bool)
def seed (w : Work) (n i : Nat) : Work :=
  ⟨put w.seen i 0,put w.pending i (g.out.degree i),put w.stack (n-i) i⟩

def take (w : Work) (x : Nat) :=
  (w.seen x == 0) && (extend t x ||
    (if extend o x then decide (w.pending x < g.out.degree x) else w.pending x == 0))

def tick (s : State) : State :=
  let w := s.w
  match s.pc with
  | .init 0 => ⟨.pop n,w⟩
  | .init (i+1) => ⟨.init i,seed g w n i⟩
  | .pop 0 => ⟨.done,w⟩
  | .pop (b+1) =>
    let x := w.stack (b+1)
    if take g o t w x then
      let k := b + g.incoming.degree x
      ⟨.sendRow (g.incoming.head x) k k,declare w x⟩
    else ⟨.pop b,w⟩
  | .sendRow 0 _ k => ⟨.pop k,w⟩
  | .sendRow (j+1) slot k =>
    ⟨.sendRow (g.incoming.link (j+1)) (slot-1) k,send w slot (g.incoming.item (j+1))⟩
  | .done => s

def legal (B : Nat) (s : State) : Prop :=
  let w := s.w
  match s.pc with
  | .init 0 => n ≤ B
  | .init (i+1) => i < n ∧ n ≤ B ∧ g.out.degree i ≤ B
  | .pop 0 => True
  | .pop (b+1) =>
    let x := w.stack (b+1)
    b+1 ≤ B ∧ x < n ∧ n ≤ B ∧ w.seen x ≤ 1 ∧ w.pending x ≤ B ∧
    g.out.degree x ≤ B ∧
    (take g o t w x = true → g.incoming.head x ≤ B ∧ b+g.incoming.degree x ≤ B)
  | .sendRow 0 slot k => slot ≤ k ∧ k ≤ B
  | .sendRow (j+1) slot k =>
    j+1 ≤ B ∧ g.incoming.link (j+1) ≤ B ∧ 0 < slot ∧ slot ≤ k ∧ k ≤ B ∧
    g.incoming.item (j+1) < n ∧ n ≤ B ∧ w.pending (g.incoming.item (j+1)) ≤ B
  | .done => True

def machine : Machine State :=
  ⟨tick g o t,legal g o t,fun s => match s.pc with | .done => true | _ => false⟩

end ATL.Complexity.CounterKernel
