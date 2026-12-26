import ATL.Satisfiability.TreeClock

/-! Composition in powers of one common base. The degree of each
product is the sum of degrees. An addition costs at most one more
than their maximum. No length-dependent iteration of this argument
is needed, since the two time recurrences are already solved. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Generate Compare

structure Under (b x i : Nat) : Prop where
  base : 2 ≤ b
  le : x ≤ b^i

namespace Under
variable {b x y i j : Nat}

theorem unit (hb : 2 ≤ b) (h : x ≤ b) : Under b x 1 :=
  ⟨hb,by simpa using h⟩

theorem raise (u : Under b x i) (h : i ≤ j) : Under b x j :=
  ⟨u.base,Nat.le_trans u.le (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) u.base) h)⟩

theorem mul (u : Under b x i) (v : Under b y j) : Under b (x*y) (i+j) :=
  ⟨u.base,by rw [Nat.pow_add]; exact Nat.mul_le_mul u.le v.le⟩

theorem add (u : Under b x i) (v : Under b y j) :
    Under b (x+y) (max i j + 1) := by
  refine ⟨u.base,?_⟩
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ u.base)
  rw [Nat.mul_two]
  exact Nat.add_le_add (u.raise (Nat.le_max_left i j)).le (v.raise (Nat.le_max_right i j)).le

theorem scan (u : Under b x i) (v : Under b y j) (h : 3 ≤ b) :
    Under b (loop x y) (i + (max j 1 + 1) + 1) := by
  have t := (u.mul (v.add (unit u.base h))).add (unit u.base (by omega : 1 ≤ b))
  exact t.raise (by omega)

end Under

/-- Only three list cardinalities require exponential allowances.
All other prices come from a fixed composition of additions and products. -/
structure Limits (b n m p h d : Nat) : Prop where
  enough : 15 ≤ b
  players : Under b n 1
  nodes : Under b m 1
  names : Under b p 1
  states : Under b h 1
  dirs : Under b d 1
  cells : Under b (3^h) 1
  letters : Under b (2^p) 1
  tables : Under b (2^(h*(d*h))) 1

namespace Limits
variable {b n m p h d : Nat} (u : Limits b n m p h d)
include u

theorem small (x : Nat) (hx : x ≤ 15) : Under b x 1 :=
  Under.unit (Nat.le_trans (by decide) u.enough) (Nat.le_trans hx u.enough)

theorem setup : Under b (cacheCost n m p h d) 16 := by
  have s := u.small
  have z := s 1 (by decide)
  have two := s 2 (by decide)
  have three := s 3 (by decide)
  have five := s 5 (by decide)
  have g : 3 ≤ b := Nat.le_trans three.le (by simp)
  have cp {x y i j} (x' : Under b x i) (y' : Under b y j) :=
    (x'.mul ((five.mul y').add three)).add z
  have sel {x i} (v : Under b x i) (w : Under b (2^x) 1) :=
    (five.mul w).add (three.mul v)
  have v := ((two.mul u.names).add z).add (sel u.names u.letters)
  have e := (cp u.dirs u.states).add (cp u.states (u.dirs.mul u.states))
  have a := e.add ((sel (u.states.mul (u.dirs.mul u.states)) u.tables).add
    (cp u.letters u.tables))
  have c := (((s 15 (by decide)).mul u.cells).add ((s 10 (by decide)).mul u.states)).add
    ((((two.mul u.cells).add z).add (u.cells.scan (u.states.scan two g) g)).add z)
  have ds := ((three.mul u.players).add z).add ((two.mul u.dirs).add z)
  exact ((((((five.mul u.nodes).add ds).add v).add a).add c).add z).raise (by decide)

theorem sweeps (hm : h = 2*m) : Under b (executionCost n m p h d) 48 := by
  subst h
  have s := u.small
  have z := s 1 (by decide)
  have two := s 2 (by decide)
  have three := s 3 (by decide)
  have g : 3 ≤ b := Nat.le_trans three.le (by simp)
  have q := u.states
  have r := q.mul (u.dirs.mul q)
  have eq := ((u.players.add two).mul u.nodes).add z
  have tr := (two.mul eq).add z
  have find := (q.mul (eq.add z)).add z
  have edge := (r.mul (tr.add z)).add z
  have size := (((two.mul u.nodes).add (two.mul u.nodes)).add z).add eq
  have req := (find.add edge).add size
  have pr := ((s 14 (by decide)).mul u.players).add z
  have lane := (pr.add req).add (s 7 (by decide))
  have mat := (u.dirs.mul ((u.dirs.mul lane).add (s 4 (by decide)))).add z
  have row := u.nodes.mul ((u.names.add (s 10 (by decide))).add mat)
  have su := r.scan ((find.add find).add z) g
  have hit := q.scan edge g
  have send := ((q.scan hit g).add (q.scan ((two.add hit).add z) g)).add three
  have one := q.scan find g
  have pair := (one.add one).add z
  have look := u.cells.scan ((pair.add pair).add z) g
  have join := u.cells.scan look g
  have ins := ((((q.scan row g).add su).add z).add (u.dirs.scan (send.add look) g)).add z
  have trial := (u.letters.mul u.tables).scan ins g
  have layer := u.cells.scan (trial.add two) g
  have inner := (layer.add z).add (u.cells.mul ((join.add layer).add two))
  have outer := z.add (u.cells.mul ((inner.add join).add two))
  exact ((outer.add look).add two).raise (by decide)

end Limits
end ATL.TreeAutomaton.Eval.Run
