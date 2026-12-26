import ATL.Complexity.ATSClauseCNFChain
import ATL.Encoding.GuardedRow

/-! Indexed writer for the CNF transformation. Input indices and loop
counters are words. Each output cell contains a unit or a triple of
signed indices. Access takes one array read and at most two tests of
the requested position. The counter records the indexed operations
specified below, with no traversal of the declared variable space. -/
namespace ATL.Complexity.ATSClauses.CNF
open Encoding.Guarded
variable {m : Nat}

/-- One empty test and zero initialization. Each nonempty node
adds a scan test, pointer advance and increment. -/
def scan : List (Lit m) → Bill Nat
  | [] => ⟨0,2⟩
  | _::c =>
    let t := scan c
    ⟨t.out+1,t.cost+3⟩

theorem scan_spec (c : List (Lit m)) :
    (scan c).out = c.length ∧ (scan c).cost = 3*c.length+2 := by
  induction c with
  | nil => simp [scan]
  | cons l c ih =>
    simp only [scan,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

/-- Count block variables and output clauses in the same pass.
The empty case uses a test and two initial values. For a clause
charge a list test, a read, an advance, four additions and a pair. -/
def shape : Form m → Bill (Nat × Nat)
  | [] => ⟨(0,1),3⟩
  | c :: f =>
    let l := scan c
    let r := shape f
    let d := l.out+1
    ⟨(d+r.out.1,(d+1)+r.out.2),l.cost+r.cost+8⟩

theorem shape_spec (f : Form m) :
    (shape f).out = (volume f,count f) ∧
    (shape f).cost = 3*occurrences f + 10*f.length+3 := by
  induction f with
  | nil => exact ⟨rfl,rfl⟩
  | cons c f ih =>
    simp only [shape,(scan_spec c).1,(scan_spec c).2,ih.1,ih.2,
      Prod.mk.injEq,count,volume_cons,occurrences,List.length_cons,
      List.map_cons,List.sum_cons]
    exact ⟨⟨trivial,by omega⟩,by omega⟩

abbrev Buffer (m b : Nat) := Array (Clause (Width m b))

/-- The negative unit at the end costs eight units for the list test,
two index operations, a signed field, the unit, a push, a counter
increment and a pair. A link costs fourteen for the test, reading
and advancing, two operations per auxiliary address, two signed
fields, a copied input literal, a triple, a push, advancing the block
counter and passing the result. -/
def segment (b : Nat) : Nat → Buffer m b → List (Lit m) → Bill (Nat × Buffer m b)
  | t, a, [] =>
    ⟨(t+1,a.push (unit (aux m b t) false)),8⟩
  | t, a, l :: c =>
    let r := segment b (t+1) (a.push (link b t l)) c
    ⟨r.out,r.cost+14⟩

theorem segment_spec (b t : Nat) (a : Buffer m b) (c : List (Lit m)) :
    (segment b t a c).out.1 = t+c.length+1 ∧
    (segment b t a c).out.2.toList = a.toList ++ chain b t c ∧
    (segment b t a c).cost = 14*c.length+8 := by
  induction c generalizing t a with
  | nil => simp [segment,chain]
  | cons l c ih =>
    simp only [segment,(ih _ _).1,(ih _ _).2.1,(ih _ _).2.2,List.length_cons,
      Array.toList_push,List.append_assoc,List.singleton_append,chain]
    exact ⟨by omega,trivial,by omega⟩

/-- The final tautology costs a test, one address, three fields,
a triple, a push and a return. Per block charge three list
operations, two address operations, a field, a unit, a push and
two reads of the returned pair, in addition to the segment. -/
def stream (b : Nat) : Nat → Buffer m b → Form m → Bill (Buffer m b)
  | _, a, [] => ⟨a.push (taut m b),9⟩
  | t, a, c :: f =>
    let p := segment b t (a.push (unit (aux m b t) true)) c
    let r := stream b p.out.1 p.out.2 f
    ⟨r.out,p.cost+r.cost+10⟩

theorem stream_spec (b t : Nat) (a : Buffer m b) (f : Form m) :
    (stream b t a f).out.toList = a.toList ++ rows b t f ∧
    (stream b t a f).cost = 14*occurrences f + 18*f.length+9 := by
  induction f generalizing t a with
  | nil => simp [stream,rows,occurrences]
  | cons c f ih =>
    simp only [stream,(ih _ _).1,(ih _ _).2,(segment_spec ..).1,
      (segment_spec ..).2.1,(segment_spec ..).2.2,Array.toList_push,
      List.append_assoc,List.singleton_append,rows,List.length_cons,
      occurrences,List.map_cons,List.sum_cons]
    exact ⟨rfl,by omega⟩

end ATL.Complexity.ATSClauses.CNF
