import ATL.Complexity.ATSFlagArray
import ATL.Complexity.ATSFlagScanTables

/-! Literal packets contain a sign and a unary variable index.
All three positions are retained, even for padded unit clauses. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses ATSPrintIndex Access

def atom (i : Nat) (b : Bool) : Word := b :: unary i
def lit {m : Nat} (l : Fin m × Bool) := atom l.1.val l.2
def triple {m : Nat} (c : Clause m) :=
  sequence id ((List.finRange 3).map (fun i => lit (c i)))

variable {X : Type} {C : Context X} {m n : X → Nat} {b : X → Bool}

theorem atom_emit (a : Num C n) (h : Bit C b) :
    Emit C (fun x => atom (n x) (b x)) := append h a

theorem atom_sign (h : Emit C (fun x => atom (n x) (b x))) : Bit C b :=
  lookup h (constant C 0) (fun i => i.getD false)

theorem atom_index (h : Emit C (fun x => atom (n x) (b x))) : Num C n :=
  suffix (constant C 1) h (fun _ => false) true

theorem triple_emit {c : (x : X) → Clause (m x)}
    (h : ∀ i, Emit C (fun x => lit (c x i))) :
    Emit C (fun x => triple (c x)) := by
  simp only [triple,sequence,List.flatMap_map]
  exact static _ (f:=fun x i => ATSFlagScan.flags (lit (c x i))) (fun i => frame (h i))

theorem component {c : (x : X) → Clause (m x)}
    (h : Emit C (fun x => triple (c x))) (i : Fin 3) : Emit C (fun x => lit (c x i)) := by
  have a := get (code:=id) (xs:=fun x => (List.finRange 3).map (fun j => lit (c x j)))
    h (constant C i.val) (by intro x; simp)
  simpa using a

def table {m n : Nat} (g : Instance m n) :=
  (List.finRange n).map (fun j => triple (g.clause j))

structure Available (C : Context X) (g : (x : X) → Instance (m x) (n x)) : Prop where
  vars : Num C m
  count : Num C n
  rows : ArrayOf C id (fun x => table (g x))

variable {g : (x : X) → Instance (m x) (n x)}

theorem Available.atClause (a : Available C g) {j : (x : X) → Fin (n x)}
    (h : Num C (fun x => (j x).val)) : Emit C (fun x => triple ((g x).clause (j x))) := by
  have p := get a.rows h (by intro x; simp [table])
  simpa [table] using p

theorem Available.up (a : Available C g) {l : X → Nat} (h : Num C l) :
    Available (extend h) (m:=fun t => m t.1) (n:=fun t => n t.1) (fun t => g t.1) :=
  ⟨lift h a.vars,lift h a.count,lift h a.rows⟩

end ATL.Complexity.ATSRetained.Family
