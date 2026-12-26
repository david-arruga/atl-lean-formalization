import ATL.Complexity.ATSClauseCNF

/-! A clause of length d uses d+1 new Boolean variables. The first
one must be true. At each position a true variable requires either
the current literal or the next variable. The final variable must
be false. An empty clause therefore yields contradictory units.

Blocks for consecutive clauses are disjoint. An extra variable
carries a tautology so the output always has a positive clause count. -/
namespace ATL.Complexity.ATSClauses.CNF
variable {m b : Nat}

abbrev Lit (m : Nat) := Fin m × Bool
abbrev Width (m b : Nat) := m+b+1

def occurrences (f : Form m) := (f.map List.length).sum
def volume (f : Form m) := f.length + occurrences f

@[simp] theorem volume_nil : volume ([] : Form m) = 0 := rfl
@[simp] theorem volume_cons (c : List (Lit m)) (f : Form m) :
    volume (c :: f) = c.length+1+volume f := by
  simp only [volume,occurrences,List.length_cons,List.map_cons,List.sum_cons]
  omega

def input (b : Nat) (i : Fin m) : Fin (Width m b) :=
  ⟨i.val,by unfold Width; omega⟩

/-- All block variables have index less than b. At b we use the
dedicated variable for the final tautology. -/
def aux (m b t : Nat) : Fin (Width m b) :=
  ⟨m + min t b,by unfold Width; omega⟩

theorem aux_val (m : Nat) {t : Nat} (h : t ≤ b) : (aux m b t).val = m+t := by
  simp [aux,Nat.min_eq_left h]

def triple (u v w : Lit m) : Clause m :=
  fun i => if i.val = 0 then u else if i.val = 1 then v else w

def unit (i : Fin m) (sign : Bool) : Clause m := fun _ => (i,sign)

def link (b t : Nat) (l : Lit m) : Clause (Width m b) :=
  triple (aux m b t,false) (input b l.1,l.2) (aux m b (t+1),true)

def taut (m b : Nat) : Clause (Width m b) :=
  triple (aux m b b,false) (aux m b b,true) (aux m b b,false)

def chain (b : Nat) : Nat → List (Lit m) → List (Clause (Width m b))
  | t, [] => [unit (aux m b t) false]
  | t, l :: c => link b t l :: chain b (t+1) c

def rows (b : Nat) : Nat → Form m → List (Clause (Width m b))
  | _, [] => [taut m b]
  | t, c :: f =>
    unit (aux m b t) true :: (chain b t c ++ rows b (t+c.length+1) f)

theorem chain_length (t : Nat) (c : List (Lit m)) :
    (chain b t c).length = c.length+1 := by
  induction c generalizing t with
  | nil => rfl
  | cons l c ih => simp only [chain,List.length_cons,ih]

theorem rows_length (t : Nat) (f : Form m) :
    (rows b t f).length = volume f + f.length + 1 := by
  induction f generalizing t with
  | nil => rfl
  | cons c f ih =>
    rw [rows,List.length_cons,List.length_append,chain_length,ih,
        List.length_cons,volume_cons]
    omega

def variables (f : Form m) := Width m (volume f)
def count (f : Form m) := volume f + f.length + 1

/-- The order of the array is the block order above. Each clause
contains exactly three indices with signs, including padded units. -/
def translate (f : Form m) : Instance (variables f) (count f) where
  clause j := (rows (volume f) 0 f).toArray[j.val]'(by
    rw [List.size_toArray,rows_length]; exact j.isLt)
  positive := Nat.succ_pos _

theorem counts (f : Form m) :
    variables f = m + f.length + occurrences f + 1 ∧
    count f = 2*f.length + occurrences f + 1 := by
  unfold variables Width count volume
  omega

end ATL.Complexity.ATSClauses.CNF
