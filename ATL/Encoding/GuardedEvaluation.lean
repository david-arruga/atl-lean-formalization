import ATL.Encoding.GuardedRow

/-! Indexed evaluation of a first-match transition program. Each profile
is supplied as an indexed vector of local action numbers. A read and a
comparison of action numbers each cost one operation. This model assumes
word-sized operands, including the constants appearing in guards.

The table pass consumes the given profile list in order. Its charge
starts after the profiles and the program are available. -/
namespace ATL.Encoding.Guarded.ToExplicit
variable {k q : Nat}

/-- A constructor case costs one. An atom also reads the profile and
compares its value. Boolean constructors pay one more operation and
charge every operand, even when the answer follows from the first. -/
def test (j : Fin k → Nat) : Guard k → Bill Bool
  | .top => ⟨true,1⟩
  | .atom a v => ⟨j a == v,3⟩
  | .neg g =>
    let x := test j g
    ⟨!x.out,x.cost + 2⟩
  | .conj g h =>
    let x := test j g
    let y := test j h
    ⟨x.out && y.out,x.cost + y.cost + 2⟩
  | .disj g h =>
    let x := test j g
    let y := test j h
    ⟨x.out || y.out,x.cost + y.cost + 2⟩

theorem test_out (j : Fin k → Nat) (g : Guard k) :
    (test j g).out = g.eval j := by
  induction g <;> simp only [test,Guard.eval, *]

theorem test_le (j : Fin k → Nat) (g : Guard k) :
    (test j g).cost ≤ 3 * g.size := by
  induction g <;> simp only [test,Guard.size] <;> omega

/-- Each visited rule pays for the list case, unpacking the rule and
branching on the test. Failure at the end returns the fallback. -/
def select (j : Fin k → Nat) (fallback : Fin q) : Rules k q → Bill (Fin q)
  | [] => ⟨fallback,2⟩
  | (g,t) :: rest =>
    let x := test j g
    if x.out then ⟨t,x.cost + 3⟩
    else
      let y := select j fallback rest
      ⟨y.out,x.cost + 3 + y.cost⟩

theorem select_out (j : Fin k → Nat) (fallback : Fin q) (rules : Rules k q) :
    (select j fallback rules).out = choose j fallback rules := by
  induction rules with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨g,t⟩ := a
    rw [select,choose]
    simp only [test_out]
    split <;> simp only [ih]

theorem select_le (j : Fin k → Nat) (fallback : Fin q) (rules : Rules k q) :
    (select j fallback rules).cost ≤ 3 * weight rules + 2 := by
  induction rules with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨g,t⟩ := a
    have := test_le j g
    rw [select,weight]
    split <;> dsimp only <;> omega

/-- Access the two program fields once for this profile. -/
def run (r : Program k q) (j : Fin k → Nat) : Bill (Fin q) :=
  let t := select j r.fallback r.rules
  ⟨t.out,t.cost + 2⟩

theorem run_out (r : Program k q) (j : Fin k → Nat) :
    (run r j).out = choose j r.fallback r.rules :=
  select_out j r.fallback r.rules

theorem run_le (r : Program k q) (j : Fin k → Nat) :
    (run r j).cost ≤ 3 * r.size := by
  have := select_le j r.fallback r.rules
  simp only [run,Program.size]
  omega

/-- One list case, a view of the profile as local values and one
output cell per entry. No sorting or elimination of repetitions. -/
def table (r : Program k q) {d : Menus k} : List (Joint d) → Bill (List (Fin q))
  | [] => ⟨[],1⟩
  | j :: xs =>
    let t := run r (values j)
    let rest := table r xs
    ⟨t.out :: rest.out,t.cost + 3 + rest.cost⟩

theorem table_out (r : Program k q) {d : Menus k} (xs : List (Joint d)) :
    (table r xs).out = xs.map r.run := by
  induction xs <;> simp only [table,List.map_nil,List.map_cons,Program.run,run_out, *]

theorem table_le (r : Program k q) {d : Menus k} (xs : List (Joint d)) :
    (table r xs).cost ≤ (3*r.size + 3) * xs.length + 1 := by
  induction xs with
  | nil => simp [table]
  | cons j xs ih =>
    have := run_le r (values j)
    simp only [table,List.length_cons,Nat.mul_succ]
    omega

end ATL.Encoding.Guarded.ToExplicit
