import ATL.Complexity.BinaryCounter

/-! Composition of silent segments and control transfer at register exits. -/
namespace ATL.Complexity
namespace Transducer

variable {n m a lo hi : Nat} {w : List Bool} {M : Transducer n a}
  {N : Transducer m a} {x y : Internal n a w}

def relabel (f : Fin n → Fin m) (x : Internal n a w) : Internal m a w :=
  ⟨f x.control,x.input,x.head,x.tape⟩

/-- Only live instructions must be simulated. A local halt may be the
entry point of another routine in the host machine. -/
def Simulates (N : Transducer m a) (M : Transducer n a) (f : Fin n → Fin m) : Prop :=
  ∀ {v : List Bool} (z : Internal n a v), M.halt z.control = false →
    N.tick (relabel f z) = (relabel f (M.tick z).1,(M.tick z).2)

theorem Silent.widen (h : Silent M lo hi x y) {l r : Nat} (hl : l ≤ lo) (hr : hi ≤ r) :
    Silent M l r x y := by
  induction h with
  | step a b c d e =>
    exact .step (Nat.le_trans hl a) (Nat.le_trans b hr)
      (Nat.le_trans hl c) (Nat.le_trans d hr) e
  | trans _ _ left right => exact left.trans right

/-- Frozen ticks at a local halt are discarded before redirecting exits. -/
theorem Silent.transfer (h : Silent M lo hi x y) {f : Fin n → Fin m}
    (sim : N.Simulates M f) (ne : x ≠ y) :
    Silent N lo hi (relabel f x) (relabel f y) := by
  induction h with
  | @step u v a b c d e =>
    have live : M.halt u.control = false := by
      cases hq : M.halt u.control with
      | false => rfl
      | true => simp [tick,hq] at e; exact (ne e).elim
    exact .step a b c d (by rw [sim u live,e])
  | @trans u v z _ _ left right =>
    by_cases h : u = v
    · subst v; exact right ne
    by_cases k : v = z
    · subst z; exact left ne
    exact (left h).trans (right k)

/-- From any reachable entry, preserve the output prefix and account for
the old high-water mark, including cells visited before this segment. -/
theorem Silent.realize (h : Silent M lo hi x y) {t : Nat} (entry : M.run w t = x) :
    ∃ u > t, M.run w u = y ∧ M.output w u = M.output w t ∧
      M.space w u ≤ max (M.space w t) (hi+1) := by
  induction h generalizing t with
  | @step x y _ _ _ r e =>
    have endRun : M.run w (t+1) = y := by rw [run,entry,e]
    refine ⟨t+1,Nat.lt_succ_self _,endRun,?_,?_⟩
    · rw [output,entry,e]; simp
    · rw [space,endRun]; omega
  | trans _ _ left right =>
    obtain ⟨s,ts,mid,om,bm⟩ := left entry
    obtain ⟨u,su,last,ou,bu⟩ := right mid
    exact ⟨u,Nat.lt_trans ts su,last,ou.trans om,by omega⟩

end Transducer

namespace CounterControl
open Transducer BinaryCounter

/-- States 0–3 test for zero, 4–7 increment. The host supplies the
remaining states and routes each pair of result flags independently. -/
structure Program (n : Nat) where
  start : Fin (8+n)
  exit : Bool → Bool → Fin (8+n)
  halt : Fin n → Bool
  instruction : Fin n → InputSymbol → Symbol 1 → Command (8+n) 1

variable {n : Nat} (P : Program n)

def entry (inc : Bool) : Fin (8+n) := ⟨if inc then 4 else 0,by split <;> omega⟩

def label (inc : Bool) (q : Fin 6) : Fin (8+n) :=
  if h : q.val < 4 then ⟨(if inc then 4 else 0) + q.val,by split <;> omega⟩
  else P.exit inc (q == 5)

def redirect (inc : Bool) (c : Command 6 1) : Command (8+n) 1 :=
  ⟨label P inc c.target,c.inputMove,c.write,c.workMove,c.emit⟩

def host : Transducer (8+n) 1 where
  start := P.start
  halt q := if h : q.val < 8 then false else P.halt ⟨q.val-8,by omega⟩
  transition q b s :=
    if h : q.val < 4 then redirect P false (command false ⟨q.val,by omega⟩ s)
    else if k : q.val < 8 then redirect P true (command true ⟨q.val-4,by omega⟩ s)
    else P.instruction ⟨q.val-8,by omega⟩ b s

theorem simulation (inc : Bool) : (host P).Simulates (machine inc) (label P inc) := by
  intro v z live
  obtain ⟨⟨q,hq⟩,i,j,t⟩ := z
  simp [machine] at live
  have casesQ : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases casesQ with rfl | rfl | rfl | rfl <;> cases inc <;> rfl


variable {w : List Bool} (i : Position w) (p : Nat) (bs : List Bool) (t : Tape)

def atMarker (q : Fin (8+n)) : Internal (8+n) 1 w :=
  ⟨q,i,p,layout p bs t⟩

theorem call (inc : Bool) :
    Silent (host P) p (p + bs.length + 1)
      (atMarker i p bs t (entry inc))
      (atMarker i p (digits inc bs) t (P.exit inc (flag inc bs))) := by
  have h := (segment i inc p bs t).transfer (simulation P inc) (by
    intro e
    have eq := congrArg Internal.control e
    change (0 : Fin 6) = done (flag inc bs) at eq
    revert eq
    cases flag inc bs <;> decide)
  cases f : flag inc bs <;> rw [f] at h <;> cases inc <;> exact h

theorem test :
    Silent (host P) p (p + bs.length + 1)
      (atMarker i p bs t (entry false)) (atMarker i p bs t (P.exit false (flag false bs))) := by
  simpa only [test_digits] using call P i p bs t false

theorem inc :
    Silent (host P) p (p + bs.length + 1)
      (atMarker i p bs t (entry true))
      (atMarker i p (digits true bs) t (P.exit true (flag true bs))) :=
  call P i p bs t true

/-- If the test exits into increment, the same interval suffices for both. -/
theorem test_then_inc (route : P.exit false (flag false bs) = entry true) :
    Silent (host P) p (p + bs.length + 1)
      (atMarker i p bs t (entry false))
      (atMarker i p (digits true bs) t (P.exit true (flag true bs))) := by
  have h := test P i p bs t
  rw [route] at h
  exact h.trans (inc P i p bs t)

theorem run_pair (route : P.exit false (flag false bs) = entry true)
    {s : Nat} (start : (host P).run w s = atMarker i p bs t (entry false)) :
    ∃ u > s, (host P).run w u =
        atMarker i p (digits true bs) t (P.exit true (flag true bs)) ∧
      (host P).output w u = (host P).output w s ∧
      (host P).space w u ≤ max ((host P).space w s) (p + bs.length + 2) :=
  (test_then_inc P i p bs t route).realize start

end CounterControl
end ATL.Complexity
