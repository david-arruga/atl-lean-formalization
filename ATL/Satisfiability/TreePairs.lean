import ATL.Satisfiability.TreeDelay

/-! A finite-control Büchi game. The existential player selects one
letter for the entire address and one relation for all active states.
The universal player chooses a direction. The empty active set accepts. -/
namespace ATL.AlternatingTree
variable {L Q : Type} {d : Nat}

structure Pair (Q : Type) where
  active : Q → Prop
  due : Q → Prop

def Pair.clear (p : Pair Q) := ∀ q, ¬ p.due q
def Pair.track (p : Pair Q) (q : Q) := p.due q ∨ (p.clear ∧ p.active q)
abbrev Family (Q : Type) (d : Nat) := Q → Fin d × Q → Prop

namespace Machine
variable (M : Machine L Q d)

def init : Pair Q := ⟨(· = M.start),fun _ => False⟩

def valid (p : Pair Q) :=
  (∀ q, p.active q → q ∈ M.states) ∧ (∀ q, p.due q → p.active q ∧ ¬ M.accepting q)

def legal (p : Pair Q) (a : L) (R : Family Q d) :=
  (∀ q, p.active q → Satisfies (M.transition q a) (R q)) ∧
  ∀ q z, R q z → p.active q ∧ z.2 ∈ M.states

def send (p : Pair Q) (R : Family Q d) (i : Fin d) : Pair Q where
  active t := ∃ q, p.active q ∧ R q (i,t)
  due t := ¬ M.accepting t ∧ ∃ q, p.track q ∧ R q (i,t)

theorem initial_valid : M.valid M.init :=
  ⟨by rintro _ rfl; exact M.initial,fun _ h => h.elim⟩

theorem child_valid {p : Pair Q} {a : L} {R : Family Q d}
    (h : M.legal p a R) (i : Fin d) : M.valid (M.send p R i) := by
  constructor
  · rintro t ⟨q,_,e⟩
    exact (h.2 q _ e).2
  · rintro t ⟨b,q,_,e⟩
    exact ⟨⟨q,(h.2 q _ e).1,e⟩,b⟩

def pre (Y : Pair Q → Prop) (p : Pair Q) :=
  ∃ a R, M.legal p a R ∧ ∀ i, Y (M.send p R i)

/-- The base already checks the successor condition. A clear position
without a legal step loses. A nonclear position with zero directions
can discharge its obligations in one vacuous step. -/
def phase (A : Pair Q → Prop) : Nat → Pair Q → Prop
  | 0, p => p.clear ∧ M.pre A p
  | k+1, p => M.pre (fun t => A t ∧ (p.clear ∨ phase A k t)) p

def refuge (A : Pair Q → Prop) :=
  ∀ p, A p → M.valid p ∧ ∃ k, M.phase A k p

def Wins := ∃ A, M.refuge A ∧ A M.init

theorem phase_mono {A B : Pair Q → Prop} (sub : ∀ p, A p → B p)
    (k : Nat) (p : Pair Q) (h : M.phase A k p) : M.phase B k p := by
  induction k generalizing p with
  | zero =>
    obtain ⟨c,a,R,l,b⟩ := h
    exact ⟨c,a,R,l,fun i => sub _ (b i)⟩
  | succ k ih =>
    obtain ⟨a,R,l,b⟩ := h
    exact ⟨a,R,l,fun i => ⟨sub _ (b i).1,(b i).2.imp_right (ih _)⟩⟩

theorem phase_up (A : Pair Q → Prop) (k : Nat) (p : Pair Q) (h : M.phase A k p) :
    M.phase A (k+1) p := by
  induction k generalizing p with
  | zero =>
    obtain ⟨c,a,R,l,b⟩ := h
    exact ⟨a,R,l,fun i => ⟨b i,Or.inl c⟩⟩
  | succ k ih =>
    obtain ⟨a,R,l,b⟩ := h
    exact ⟨a,R,l,fun i => ⟨(b i).1,(b i).2.imp_right (ih _)⟩⟩

end Machine
end ATL.AlternatingTree
