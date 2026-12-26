import ATL.Complexity.ATSSNSATLink

/-! Indexed storage for repeated CNF clauses. The prefix is stored
once for all levels. Each control block has its own vector. Access
after packing requires a range test, an optional subtraction and
at most three indexed vector reads. -/
namespace ATL.Complexity.ATSSNSAT.Link

variable {m n p : Nat}

abbrev Packed (m p : Nat) := Vector (Var m p × Bool) 3

structure Store (m n p : Nat) where
  common : Vector (Packed m p) n
  controls : Vector (Vector (Packed m p) (3*p)) p

def read (s : Store m n p) (r : Fin p) (j : Fin (n+3*p)) : Triple m p :=
  if h : j.val < n then fun i => s.common[j.val][i.val]
  else fun i => (s.controls[r.val][j.val-n]'(by omega))[i.val]

variable (x : ATSClauses.Instance m n) (slot : Bool → Fin p → Fin m)

/-- The base array is accessed only once for each literal.
Controls use the slot map as an indexed two-by-p table. -/
def pack : Store m n p where
  common := Vector.ofFn fun j => Vector.ofFn fun i =>
    let l := x.clause j i
    (.inl l.1,l.2)
  controls := Vector.ofFn fun r => Vector.ofFn fun a =>
    Vector.ofFn (control slot r ⟨a.val/3,by omega⟩ ⟨a.val%3,by omega⟩)

theorem read_pack (r : Fin p) (j : Fin (n+3*p)) :
    read (pack x slot) r j = (join x slot).clause r j := by
  funext i
  simp only [read,join,locate,pack]
  split <;> simp only [fetch,Vector.getElem_ofFn,Fin.eta]

def stored : Instance m (n+3*p) p :=
  let s := pack x slot
  ⟨read s,by
    intro r j i t e
    unfold s at e
    rw [read_pack] at e
    exact (join x slot).earlier r j i t e,
    (join x slot).positive⟩

theorem stored_eq : stored x slot = join x slot := by
  have a : read (pack x slot) = (join x slot).clause :=
    funext fun r => funext fun j => read_pack x slot r j
  unfold stored
  simp only [a]

end ATL.Complexity.ATSSNSAT.Link
