import ATL.Encoding.ArrivalMenuEndpoint

/-! A simulation bound computable from the two input stacks alone.
The controller halts by its own done test. No hit count is an input. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags Slices Wire.Pull.Header
variable {k p : Nat}

theorem size (xs : List Item) :
    (Tape.stream xs).length ≤ Tape.passed xs ∧
    Tape.passed xs ≤ 2*(Tape.stream xs).length := by
  induction xs with
  | nil => simp [Tape.stream,Tape.passed]
  | cons x xs ih =>
    simp only [Tape.stream,Tape.passed,List.flatMap_cons,List.map_cons,List.sum_cons,
      Tape.frame,List.length_append,putHeader_length,List.length_nil] at ih ⊢
    omega

theorem ones_header (n : Nat) (s : Word) : ones (putHeader n s) = n + ones s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putHeader,ones,ih]; simp only [Bool.toNat_true]; omega

theorem requests (d : Menus k) : ones (input d) = choices d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [input_step,ones_header,ih]
    simp only [choices,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    rfl

def fuel (s c : Word) := 34*(ones s*c.length)+1

theorem clocks (u b : Nat) (r : Part k p) (h : b+entries r.menus ≤ u) :
    let n := fuel (input r.menus) (Tape.stream (items u b r))
    duration u b r ≤ n ∧ n ≤ 34*(Tape.render u (build b) r).visits+1 := by
  have t := limit u b r h
  have l := size (items u b r)
  have f := Nat.mul_le_mul_left (choices r.menus) l.1
  have g := Nat.mul_le_mul_left (choices r.menus) l.2
  rw [Nat.mul_left_comm _ 2] at g
  have v : (Tape.render u (build b) r).visits = choices r.menus * Tape.passed (items u b r) := by
    rw [Tape.render_eq _ _ _ h]
    rfl
  rw [v] at t ⊢
  simp only [fuel,requests]
  omega

def execute : Nat → State → State
  | 0,x => x
  | n+1,x => match x with
    | done .. => x
    | _ => execute n (step x)

theorem agrees (n : Nat) (x : State) : execute n x = run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x <;> first | exact (stable _ _ _ _ _).symm | exact ih _

end ATL.Encoding.Listed.Forward.MenuControl
