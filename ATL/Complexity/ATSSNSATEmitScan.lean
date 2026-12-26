import ATL.Complexity.ATSSNSATIndex
import ATL.Complexity.ATSClauseEmitTape

/-! Number positions during the successor scan. The executable
enumerator pairs states with consecutive indices. Its specification
uses the unique position in the directory. No inverse searches are
performed when emitting the ATS. -/
namespace ATL.Complexity.ATSSNSAT.Emit
open ATSClauses.Emit
variable {m n p : Nat}

abbrev Place (n p : Nat) := Fin (states n p).length
abbrev Point (n p : Nat) := Place n p × State n p

def points (n p : Nat) : List (Point n p) :=
  let ts := states n p
  (List.finRange ts.length).zip ts

theorem points_length (n p : Nat) : (points n p).length = (8*n+3)*p := by
  simp [points,states_length]

variable (x : Instance m n p)

theorem points_order : points n p =
    (List.finRange (states n p).length).map fun i => (i,(directory x).points.decode i) := by
  unfold points
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_zip,List.getElem_finRange]
    rfl

theorem points_data : points n p =
    (states n p).map fun s => ((directory x).points.encode s,s) := by
  unfold points
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_zip,List.getElem_finRange]
    exact Prod.ext ((directory x).points.encode_decode ⟨i,by simpa using hi⟩).symm rfl

variable (s : State n p) (a : Player m p) (v : Action n a)

/-- Indexed literal and small-counter operations as in the
three-literal writer. Per location reserve 64 operations for
building the level block and pairing it with its ordinal, including
the length scan, and 63 for state dispatch, membership and iterator
management. A variable proposal compares at most three signed
positions. Comparing pattern states needs three bit comparisons.
The ordered list of eight Boolean triples is a fixed table. Every
retained ordinal adds one list cell. Initialization costs 12. -/
def scan : List (Point n p) → List (Place n p) × Nat
  | [] => ([],12)
  | (i,t)::ts =>
    let r := scan ts
    if allowed x s a v t then (i::r.1,r.2+128) else (r.1,r.2+127)

theorem scan_out (l : List (State n p)) :
    (scan x s a v (l.map fun t => ((directory x).points.encode t,t))).1 =
      (l.filter (allowed x s a v)).map (directory x).points.encode := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,scan,List.filter_cons]
    split <;> simp only [ih,List.map_cons]

theorem scan_exact (l : List (Point n p)) :
    (scan x s a v l).2 = 127*l.length + (scan x s a v l).1.length + 12 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨i,t⟩ := t
    rw [scan,List.length_cons]
    split <;> simp only [List.length_cons] <;> omega

def selected := scan x s a v (points n p)

theorem selected_out :
    (selected x s a v).1 = (list x s a v).map (directory x).points.encode := by
  rw [selected,points_data x,scan_out]
  rfl

theorem selected_bound :
    (selected x s a v).1.length ≤ (8*n+3)*p ∧
    (selected x s a v).2 ≤ 128*((8*n+3)*p)+12 := by
  have e := scan_exact x s a v (points n p)
  rw [points_length] at e
  have h : (selected x s a v).1.length ≤ (8*n+3)*p := by
    rw [selected_out,List.length_map]
    exact list_bound x s a v
  exact ⟨h,by unfold selected at *; omega⟩

end ATL.Complexity.ATSSNSAT.Emit
