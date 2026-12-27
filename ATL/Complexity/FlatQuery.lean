import ATL.Complexity.FlatMatrix

/-! Produce exactly the existing flat reduction on decoding. Masks have one
coordinate for each variable after the first block. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}

def allOf (a : Fin m) (xs : List (Tree k m)) := xs.foldr both (top k a)

theorem all_decode (a : Fin m) {I : Type} (f : I → Tree k m) (xs : List I) :
    (allOf a (xs.map f)).decode = Formula.conjunction a (xs.map fun i => (f i).decode) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change Formula.conj _ (allOf a (xs.map f)).decode = _
    rw [ih]
    rfl

def bundle (op : Tree k m → Tree k m → Tree k m) (c : Vector Bool k) (i : Fin m) :=
  op (.next c (.atom i)) (.next c (.neg (.atom i)))
def outer (k : Nat) (i : Fin p) :=
  bundle InputFormula.disj (Vector.ofFn fun _ : Fin k => false) (i.castAdd k)
def own (p : Nat) (i : Fin k) :=
  bundle both (Vector.ofFn fun j => j == i) (Fin.natAdd p i)
def mask (r t : Nat) := Vector.ofFn (Implicit.Projection.first r (r+t))

def query (r t : Nat) (a : Fin (p+(r+t))) (f : CNF.Form (p+(r+t))) :=
  both (allOf a ((List.finRange p).map (outer (r+t))))
    (both (allOf a ((List.finRange (r+t)).map (own p)))
      (.neg (.next (mask r t) (.neg (matrix (r+t) a f)))))

theorem outer_decode (i : Fin p) : (outer k i).decode = Flat.outer k i := by
  have e : InputFormula.members (Vector.ofFn fun _ : Fin k => false) = fun _ => False := by
    funext j
    simp [InputFormula.members]
  simp only [outer,bundle,InputFormula.decode,e,Flat.outer]

theorem own_decode (i : Fin k) : (own p i).decode = Flat.own p i := by
  have e : InputFormula.members (Vector.ofFn fun j => j == i) = (· = i) := by
    funext j
    simp [InputFormula.members]
  simp only [own,both,bundle,InputFormula.decode,e,Flat.own,Formula.conj]

theorem both_decode (f g : Tree k m) : (both f g).decode = Formula.conj f.decode g.decode := rfl

theorem query_decode (a : Fin (p+(r+t))) (f : CNF.Form (p+(r+t))) :
    (query r t a f).decode = Flat.reduce (Flat.universal r t) (matrix (r+t) a f).decode := by
  have e : InputFormula.members (mask r t) = Flat.universal r t := by
    funext i
    simp [mask,Implicit.Projection.first,Flat.universal,InputFormula.members]
  simp only [query,both_decode,all_decode,own_decode,outer_decode,InputFormula.decode,e,
    Flat.reduce,baseAtom]

end ATL.Complexity.FlatSAT
