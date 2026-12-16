import ATL.Complexity.IndexKernel

/-! Exact reset and insertion paths. Only initialized cells are ever
read, even when the previous contents of the banks are arbitrary. -/
namespace ATL.Complexity.IndexRun
open IndexMemory IndexKernel IndexBuild WordPath

variable (a : Input) (E B : Nat)
local notation "M" => machine a E

theorem reset (s : Store) (k : Nat) (le : k ≤ B) :
    Path M B ⟨.reset k,s.out⟩ (3*k+1) ⟨.test 0,(init s k).out⟩ ∧
    Path M B ⟨.reset k,s.incoming⟩ (3*k+1) ⟨.test 0,(init s k).incoming⟩ := by
  induction k generalizing s with
  | zero =>
    constructor <;> exact .step rfl le (.refl _)
  | succ k ih =>
    have l : k ≤ B := by omega
    obtain ⟨p,q⟩ := ih (wipe s k) l
    rw [show 3*(k+1)+1 = 3*k+1+1+1+1 by omega]
    constructor
    · exact .step rfl le (.step rfl l (.step rfl l p))
    · exact .step rfl le (.step rfl l (.step rfl l q))

theorem one (r : Rows) (j u v : Nat) (small : j < E) (cap : E ≤ B)
    (key : a.keys (j+1) = u) (val : a.values (j+1) = v)
    (hu : u ≤ B) (hv : v ≤ B) (head : r.head u ≤ j) (degree : r.degree u ≤ j) :
    Path M B ⟨.test j,r⟩ 11 ⟨.test (j+1),push r (j+1) u v⟩ := by
  have l : j+1 ≤ B := by omega
  have h : r.head u ≤ B := by omega
  have d : r.degree u+1 ≤ B := by omega
  refine .step rfl ⟨by omega,cap⟩ ?_
  change Path M B ⟨if j = E then PC.done else PC.advance j,r⟩ 10 _
  rw [if_neg (Nat.ne_of_lt small)]
  refine .step rfl l (.step rfl ⟨l,key.symm ▸ hu⟩ ?_)
  change Path M B ⟨.value (j+1) (a.keys (j+1)),r⟩ 8 _
  rw [key]
  refine .step rfl ⟨l,val.symm ▸ hv⟩ ?_
  change Path M B ⟨.oldHead (j+1) u (a.values (j+1)),r⟩ 7 _
  rw [val]
  refine .step rfl ⟨hu,h⟩ (.step rfl ⟨l,h⟩ (.step rfl ⟨l,hv⟩ (.step rfl ⟨hu,l⟩ ?_)))
  exact .step rfl ⟨hu,Nat.le_trans degree (by omega)⟩
    (.step rfl d (.step rfl ⟨hu,d⟩ (.refl _)))

theorem finish (r : Rows) (cap : E ≤ B) :
    Path M B ⟨.test E,r⟩ 1 ⟨.done,r⟩ := by
  refine .step rfl ⟨cap,cap⟩ ?_
  change Path M B ⟨if E = E then PC.done else PC.advance E,r⟩ 0 _
  rw [if_pos rfl]; exact .refl _

end ATL.Complexity.IndexRun
