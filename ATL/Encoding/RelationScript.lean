import ATL.Encoding.RelationIndexed

/-! Static control for the nested menu writer. A primitive sees exactly
the fifteen top symbols. Tests cost one transition, including the last
failed test. There is no data-dependent call stack. -/
namespace ATL.Encoding.Listed.Relation.VM.Script
open Forward Stack

abbrev Heads := Bank (Option Bool)
abbrev Data := Bank Word

inductive Cmd where
  | act (f : Heads → Bank Op)
  | seq (a b : Cmd)
  | loop (test : Heads → Bool) (body : Cmd)

scoped infixr:55 " ⋄ " => Cmd.seq

inductive Runs : Cmd → Data → Data → Nat → Prop where
  | act (f : Heads → Bank Op) (x : Data) : Runs (.act f) x (applyOps x (f (top x))) 1
  | seq {a b x y z t u} : Runs a x y t → Runs b y z u → Runs (a ⋄ b) x z (t+u)
  | stop {f a x} : f (top x) = false → Runs (.loop f a) x x 1
  | more {f a x y z t u} : f (top x) = true → Runs a x y t → Runs (.loop f a) y z u →
      Runs (.loop f a) x z (1+t+u)

abbrev Ins := Heads → Nat × Bank Op

def size : Cmd → Nat
  | .act _ => 1
  | .seq a b => size a + size b
  | .loop _ a => 1 + size a

/-- Absolute jumps, with entry i and external continuation j. -/
def compile : Cmd → Nat → Nat → List Ins
  | .act f,_,j => [fun h => (j,f h)]
  | .seq a b,i,j => compile a i (i+size a) ++ compile b (i+size a) j
  | .loop f a,i,j => (fun h => (if f h then i+1 else j,idle)) :: compile a (i+1) i

theorem length (s : Cmd) (i j : Nat) : (compile s i j).length = size s := by
  induction s generalizing i j with
  | act => rfl
  | seq a b ha hb => rw [compile,size,List.length_append,ha,hb]
  | loop f a h => rw [compile,size,List.length_cons,h,Nat.add_comm]

/-- One fence and one halt in addition to the static instruction slots. -/
abbrev PC (c : List Ins) := Fin (c.length+2)

def pc (c : List Ins) (i : Nat) : PC c := ⟨min i (c.length+1),by omega⟩

def rule (c : List Ins) (i : PC c) (h : Heads) : PC c × Bank Op :=
  match c[i.val]? with
  | none => (pc c (c.length+1),idle)
  | some g => (pc c (g h).1,(g h).2)

def prog (c : List Ins) : Local.Program (PC c) :=
  ⟨rule c,fun i => i.val == c.length+1⟩

def st (c : List Ins) (i : Nat) (x : Data) : Local.State (PC c) := ⟨pc c i,x⟩

theorem single (c pre post : List Ins) (f : Ins) (x : Data)
    (e : c = pre ++ f::post) :
    Local.step (prog c) (st c pre.length x) =
      st c (f (top x)).1 (applyOps x (f (top x)).2) := by
  have a : pre.length < c.length := by rw [e,List.length_append,List.length_cons]; omega
  have b : c[pre.length]? = some f := by rw [e,List.getElem?_append_right (by omega)]; simp
  simp only [Local.step,prog,st,pc,rule,Nat.min_eq_left (show pre.length ≤ c.length+1 by omega),
    beq_eq_false_iff_ne.mpr (show pre.length ≠ c.length+1 by omega),Bool.false_eq_true,if_false,b]

end ATL.Encoding.Listed.Relation.VM.Script
