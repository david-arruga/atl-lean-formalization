import ATL.Satisfiability.HintikkaFiniteRun

/-! A separate input transformation, not part of GS09. Declare the signs
of temporal targets at every state by conjoining an always-true invariant.
SR itself, including its inclusion-minimality test, stays unchanged. -/
namespace ATL.Hintikka.Tableau.Prepare
open Form Board
variable {n : Nat} {P S : Type}
abbrev Fs (n : Nat) (P : Type) := List (F n P)

def pivots : F n P → Fs n P
  | atom _ => []
  | neg a | next _ a => pivots a
  | imp a b => pivots a ++ pivots b
  | always _ a => a :: pivots a
  | «until» _ a b => b :: (pivots a ++ pivots b)

def test (p : P) : Fs n P → F n P
  | [] => top p
  | a :: l => conj (imp a a) (test p l)

def guard (p : P) (f : F n P) := always (fun _ => False) (test p (pivots f))
def input (p : P) (f : F n P) := conj f (guard p f)

theorem true_test (M : Model (Fin n) S P) (s : S) (p : P) (l : Fs n P) :
    extended M s (test p l) := by
  induction l with
  | nil => rw [test,top,extended,core,M.satisfies_imp]; exact id
  | cons a l ih =>
    rw [test,extended_conj]
    exact ⟨by rw [extended,core,M.satisfies_imp]; exact id,ih⟩

theorem true_guard (M : Model (Fin n) S P) (s : S) (p : P) (f : F n P) :
    extended M s (guard p f) := by
  apply M.safe_of_invariant (fun _ => False) _ (fun _ => True) _ s trivial
  exact fun t _ => ⟨true_test M t p (pivots f),fun _ h => h.elim,fun _ _ => trivial⟩

theorem equivalent (M : Model (Fin n) S P) (s : S) (p : P) (f : F n P) :
    extended M s (input p f) ↔ extended M s f := by
  rw [input,extended_conj]
  exact ⟨And.left,fun h => ⟨h,true_guard M s p f⟩⟩

theorem decides {D : Label n P} (d : Closed D) (p : P) (l : Fs n P)
    (h : D (test p l)) : ∀ a ∈ l, D (neg a) ∨ D a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨t,r⟩ := d.unpack h
    intro b m
    rcases List.mem_cons.mp m with rfl|u
    · exact d.imply _ _ t
    · exact ih r b u

theorem pivot_count (f : F n P) : (pivots f).length ≤ size f := by
  induction f <;> simp only [pivots,size,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem pivot_size (f : F n P) : ∀ a ∈ pivots f, size a ≤ size f := by
  induction f <;> simp only [pivots,size,List.mem_append,List.mem_cons,List.not_mem_nil] <;> grind

theorem test_size (p : P) (l : Fs n P) (k : Nat) (b : ∀ a ∈ l, size a ≤ k) :
    size (test p l) ≤ 3 + l.length * (4 + 2*k) := by
  induction l with
  | nil => simp [test,top,size]
  | cons a l ih =>
    have := ih (fun x h => b x (.tail _ h))
    have := b a List.mem_cons_self
    simp only [test,conj,size,List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem input_size (p : P) (f : F n P) :
    size (input p f) ≤ 7 + size f + size f * (4 + 2 * size f) := by
  have := test_size p (pivots f) _ (pivot_size f)
  have := Nat.mul_le_mul_right (4+2*size f) (pivot_count f)
  simp only [input,conj,guard,size]
  omega

end ATL.Hintikka.Tableau.Prepare
