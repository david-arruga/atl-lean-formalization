import ATL.Satisfiability.TreeCache

/-! A clock starting from a typed input. The original proposition
universe does not control any enumeration. Projection supplies both
the width and the formula, and its counted node total sets the menu. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work FinalTree Model.Moore
variable {n p : Nat}

def atMenu (f : InputFormula n p) (b : Bill Nat) :=
  b.bind fun k => if hk : 0 < k then reserve (run hk f) 1 else ⟨false,1⟩

def solve (f : InputFormula n p) (m : Nat) :=
  atMenu f (menu n m)

theorem solve_spec (f : InputFormula n p) :
    Pays (solve f f.decode.nodeCount) (decideSAT f)
      (3*n+6 + (cost n f.decode.nodeCount p (directions n f.decode.nodeCount) + 1)) := by
  simp only [solve,atMenu,menu_spec,Bill.bind,dif_pos (uniformMoves_pos ..)]
  exact ⟨(run_spec _ f).1,Nat.add_le_add_left (Nat.succ_le_succ (run_spec _ f).2) _⟩

def withWidth (t : Prepare.Info n p) (e : p = t.width) :=
  solve (cast (congrArg (InputFormula n) e) t.formula) t.nodes

theorem withWidth_eq (t : Prepare.Info n p) (e : p = t.width) :
    withWidth t e = solve t.formula t.nodes := by
  obtain ⟨g,w,m⟩ := t
  change p = w at e
  subst w
  rfl

def clock (f : InputFormula n p) : Bill Bool :=
  let t := Prepare.prepare f
  have e : (ids f).length = t.out.width :=
    (congrArg Prepare.Info.width (Prepare.prepare_out f)).symm
  let r := withWidth t.out e
  ⟨r.out,t.probes + r.probes⟩

def total (n m p : Nat) :=
  m*(3*m+11)+2 + (3*n+6 + (cost n m p (directions n m) + 1))

theorem clock_spec (f : InputFormula n p) :
    Pays (clock f) (search f) (total n f.decode.nodeCount (ids f).length) := by
  have s := solve_spec (projected f)
  rw [projected_length] at s
  simp only [clock,withWidth_eq,Prepare.prepare_out]
  exact ⟨s.1,Nat.add_le_add (Prepare.prepare_le f) s.2⟩

theorem clock_measured (f : InputFormula n p) : (clock f).out = (timed f).out :=
  (clock_spec f).1.trans (timed_out f).symm

theorem clock_correct (players : 0 < n) (f : InputFormula n p) :
    (clock f).out = true ↔ ConcurrentSat players f.decode := by
  rw [(clock_spec f).1,search_iff players]

end ATL.TreeAutomaton.Eval.Run
