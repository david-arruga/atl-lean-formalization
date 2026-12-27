import ATL.Complexity.ATSCheckedDomain

/-! Locating a right sibling costs a bounded rescan over the left
subtree. Pending slots and unused token budget thread through both
children. The original suffix need not be a valid formula. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack ATSRetained.Family
variable {k p : Nat}

def Segment (k p : Nat) (w r : Word) (s u : Nat) :=
  ∀ n, w.length ≤ n → ∃ t m, t+2*r.length ≤ 2*w.length ∧ r.length ≤ m ∧
    scanner.runFrom (entry k p n s w) t = entry k p m u r

theorem Segment.chain {w r v : Word} {s u b : Nat}
    (a : Segment k p w r s u) (d : Segment k p r v u b) : Segment k p w v s b := by
  intro n l
  obtain ⟨i,m,e,j,h⟩ := a n l
  obtain ⟨t,z,g,f,r⟩ := d m j
  exact ⟨i+t,z,by omega,f,by rw [Program.runFrom_add,h,r]⟩

theorem Token.segment {w r : Word} {d : Nat} (h : Token k p w d r) (s : Nat) :
    Segment k p w r (s+1) (s+d) := by
  intro n l
  have g := h.short
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨t,u,e⟩ := h.step n s
    exact ⟨t,n,u,by omega,e⟩

theorem subtree (f : InputFormula k p) (r : Word) (s : Nat) :
    Segment k p (putTree f r) r (s+1) s := by
  induction f generalizing r s with
  | atom i => exact (Token.atom i r).segment s
  | neg f ih => exact ((Token.neg (putTree f r)).segment s).chain (ih r s)
  | disj f g ih jh =>
    exact ((Token.disj (putTree f (putTree g r))).segment s).chain
      ((ih _ (s+1)).chain (jh r s))
  | next c f ih => exact ((Token.next c (putTree f r)).segment s).chain (ih r s)
  | always c f ih => exact ((Token.always c (putTree f r)).segment s).chain (ih r s)
  | «until» c f g ih jh =>
    exact ((Token.until c (putTree f (putTree g r))).segment s).chain
      ((ih _ (s+1)).chain (jh r s))

def sibling (k p : Nat) (w : Word) :=
  (scanner.runFrom (entry k p w.length 1 w) (2*w.length+1)).stacks .src

theorem sibling_eq (f : InputFormula k p) (r : Word) : sibling k p (putTree f r) = r := by
  obtain ⟨t,n,h,_,e⟩ := subtree f r 0 _ (Nat.le_refl _)
  have a : scanner.Path (entry k p n 0 r) 1 (pos .done r n 0 k (indexWidth p) 0) := by
    cases n <;> exact .step rfl
  have b : scanner.Path (entry k p (putTree f r).length 1 (putTree f r)) t
      (entry k p n 0 r) := ⟨_,Nat.le_refl _,e⟩
  unfold sibling
  rw [scanner.stable (b.trans a) (b:=true) rfl (by omega)]
  rfl

theorem siblingEmit {X : Type} {C : Context X} {k p : X → Nat} {w : X → Word}
    (a : Num C k) (b : Num C p) (hp : ∀ x, 0 < p x) (h : Emit C w) :
    Emit C (fun x => sibling (k x) (p x) (w x)) := port .src a b hp h (size h)

end ATL.Complexity.ATSPromise.Syntax
