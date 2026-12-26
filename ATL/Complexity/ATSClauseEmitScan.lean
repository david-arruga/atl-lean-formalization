import ATL.Complexity.ATSClauseEmitTape

/-! MC-011. Number locations in order by zipping the enumerated
patterns with their positions. No search for a position occurs in
the executable generator. A root proposal tests every location
and retains the actual ordinal for output. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat}

abbrev Point (n : Nat) := S n × State n

def points (n : Nat) : List (Point n) :=
  let ts := states n
  (List.finRange ts.length).zip ts

theorem points_length (n : Nat) : (points n).length = 8*n+1 := by
  simp [points,states_length]

theorem points_order (n : Nat) :
    points n = (List.finRange (states n).length).map fun i => (i,decode i) := by
  unfold points
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_zip,List.getElem_finRange]
    rfl

theorem points_data (n : Nat) :
    points n = (states n).map fun s => (encode s,s) := by
  unfold points
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_zip,List.getElem_finRange]
    exact Prod.ext (encode_decode (n := n) ⟨i,by simpa using hi⟩).symm rfl

variable (x : Instance m n) (a : Player m) (v : Action n a)

/-- The clause challenger uses an index comparison. The variable
test visits at most three positions. We charge a fixed block for
all three even on short-circuit paths. The loop includes the cost
of enumerating and numbering the points, including skipped points.
The ordered list of eight Boolean triples is a fixed table. -/
def scan : List (Point n) → List (S n) × Nat
  | [] => ([],8)
  | (i,t) :: ts =>
    let r := scan ts
    if bit x a v t then (i :: r.1, r.2+64) else (r.1,r.2+63)

theorem scan_bound (ts : List (Point n)) :
    (scan x a v ts).2 ≤ 64*ts.length+8 := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons p ts ih =>
    obtain ⟨i,t⟩ := p
    rw [scan,List.length_cons]
    split <;> dsimp only <;> omega

theorem scan_out (ts : List (State n)) :
    (scan x a v (ts.map fun t => (encode t,t))).1 = (ts.filter (bit x a v)).map encode := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,scan,List.filter_cons]
    split <;> simp only [ih,List.map_cons]

/-- Every non-root location is a singleton self-loop. The point
already carries its number, so no search is needed. -/
def members (p : Point n) : List (S n) × Nat :=
  match p.2 with
  | none => scan x a v (points n)
  | some _ => ([p.1],3)

theorem members_out (s : State n) :
    (members x a v (encode s,s)).1 = (list x s a v).map encode := by
  cases s with
  | none => rw [members,points_data,scan_out]; rfl
  | some t => rfl

end ATL.Complexity.ATSClauses.Emit
