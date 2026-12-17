import ATL.Complexity.SATObligation

/-! Eager scans expose a word-comparison count even for a rejected
candidate. One probe tests equality with a single selected payload. -/
namespace ATL.Complexity.SATRowScan
open Encoding SATObligation SATIntervals TypeElimination

abbrev Domain := List Word

def probes (row : Domain) (q : Word) := row.map (fun a => a == q)
def found (row : Domain) (q : Word) := (probes row q).any id
def answers (row : Domain) (r : Rule) := (requests r).map (probes row)
def passes (row : Domain) (r : Rule) :=
  accept r ((answers row r).map fun bits => bits.any id)
def valid (rules : List Rule) (row : Domain) := (rules.map (passes row)).all id

theorem member (row : Domain) (q : Word) : found row q = true ↔ q ∈ row := by
  simp [found,probes]

theorem result (row : Domain) (r : Rule) : passes row r = eval r (found row) := by
  simp [passes,answers,List.map_map,eval,Function.comp_def]
  rfl

theorem consistent {k p : Nat} (row : List (InputFormula k p)) (f : InputFormula k p) :
    passes (row.map payload) (compile k p (payload f)) = true ↔ localRule (· ∈ row) f := by
  rw [result,local_iff]
  have e : (fun a : InputFormula k p => found (row.map payload) (payload a) = true) =
      (fun a => a ∈ row) := by
    funext a
    apply propext
    simp [member,payload_inj]
  rw [e]

def checks (rules : List Rule) (row : Domain) :=
  rules.flatMap (fun r => (answers row r).flatten)

theorem per_rule (row : Domain) (r : Rule) :
    (answers row r).flatten.length = (requests r).length * row.length := by
  unfold answers
  induction requests r with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [probes,Nat.add_comm]

theorem per_row (rules : List Rule) (row : Domain) :
    (checks rules row).length ≤ 4*rules.length*row.length := by
  induction rules with
  | nil => simp [checks]
  | cons a rs ih =>
    have cap := Nat.mul_le_mul_right row.length (arity a)
    unfold checks at *
    rw [List.flatMap_cons,List.length_append,per_rule,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.mul_one]
    omega

end ATL.Complexity.SATRowScan
