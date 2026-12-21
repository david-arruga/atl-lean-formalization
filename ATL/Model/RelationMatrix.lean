import ATL.Model.RelationFaithful

namespace ATL.RelationCheck
variable {q r p k : Nat}

structure Table (q p : Nat) where
  labels : Vector (Vector Bool p) q
  moves : Vector (Menu (Fin q)) q

def Table.menu (X : Table q p) (s : Fin q) := X.moves[s.val]
def Table.bit (X : Table q p) (s : Fin q) (a : Fin p) := X.labels[s.val][a.val]

abbrev Matrix (q r : Nat) := Vector (Vector Report r) q

def tabulate (f : Fin q → Fin r → Report) : Matrix q r :=
  Vector.ofFn fun s => Vector.ofFn (f s)

def cell (D : Matrix q r) (s : Fin q) (t : Fin r) : Report := D[s.val][t.val]
def get (D : Matrix q r) (s : Fin q) (t : Fin r) := (cell D s t).result

theorem at_tabulate (f : Fin q → Fin r → Report) (s t) :
    cell (tabulate f) s t = f s t := by simp [cell,tabulate]

variable (X : Table q p) (Y : Table r p) (back : Bool)

def start (s : Fin q) (t : Fin r) : Report :=
  ⟨(List.finRange p).all fun a => X.bit s a == Y.bit t a,0⟩

/-- Count both tests even at pairs already removed. No call to a
previous iteration occurs in either reply search. -/
def update (D : Matrix q r) (s : Fin q) (t : Fin r) : Report :=
  let old := cell D s t
  let f := matchesAt (get D) (X.menu s) (Y.menu t)
  let b := if back then matchesAt (fun v u => get D u v) (Y.menu t) (X.menu s) else ⟨true,0⟩
  ⟨old.result && f.result && b.result,old.reads + f.reads + b.reads⟩

def compute : Nat → Matrix q r
  | 0 => tabulate (start X Y)
  | n+1 =>
    let D := compute n
    tabulate (update X Y back D)

def answer (s : Fin q) (t : Fin r) := get (compute X Y back (q*r)) s t

def directions (b : Bool) : Nat := if b then 2 else 1

theorem pair_reads (n : Nat) (s : Fin q) (t : Fin r) :
    (cell (compute X Y back n) s t).reads =
      n*directions back*(mass (X.menu s)*mass (Y.menu t)) := by
  induction n with
  | zero => simp [compute,at_tabulate,start]
  | succ n ih =>
    rw [compute,at_tabulate,update]
    cases back <;> simp only [directions,if_true,Bool.false_eq_true,if_false,reads,ih,
      Nat.succ_mul,Nat.mul_comm (mass (Y.menu t))] <;> omega

end ATL.RelationCheck
