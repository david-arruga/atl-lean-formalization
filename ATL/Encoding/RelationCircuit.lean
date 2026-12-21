import ATL.Encoding.RelationBarrier

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck

variable {q r p : Nat}

abbrev Key (q r : Nat) := Fin q × Fin r

def pairs (q r : Nat) : List (Key q r) :=
  (List.finRange q).flatMap fun i => (List.finRange r).map fun j => (i,j)

@[simp] theorem count (q r : Nat) : (pairs q r).length = q*r := by
  simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate_nat]

def addr (i : Key q r) := (pairs q r).idxOf i

theorem range (i : Key q r) : addr i < q*r := by
  rw [← count,addr,List.idxOf_lt_length_iff]
  exact List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩

def value (D : Matrix q r) (i : Key q r) := get D i.1 i.2
def memory (D : Matrix q r) := (pairs q r).map (value D)

@[simp] theorem memory_size (D : Matrix q r) : (memory D).length = q*r := by simp [memory]

theorem address (D : Matrix q r) (i : Key q r) :
    (memory D)[addr i]? = some (value D i) := by
  have a : addr i < (pairs q r).length := by rw [count]; exact range _
  have g : (pairs q r)[addr i] = i := List.getElem_idxOf a
  rw [memory,List.getElem?_map,List.getElem?_eq_getElem a,g]
  rfl

variable {S T α : Type}

def test (f : S → T → α) (xs : Menu S) (ys : Menu T) : Expr α :=
  Expr.fold true (fun x => Expr.fold false (fun y =>
    Expr.fold true (fun v => Expr.fold false (fun u => .read (f u v)) x) y) ys) xs

theorem test_eq (f : S → T → α) (xs : Menu S) (ys : Menu T) (v : α → Bool) :
    (test f xs ys).eval v = (matchesAt (fun i j => v (f i j)) xs ys).result := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Expr.all,Expr.any,Expr.eval,matchesAt_eq]

variable (X : Table q p) (Y : Table r p) (back : Bool)

def label (a b : Bool) : Expr Empty :=
  .gate false (.gate true (.lit a) (.lit b)) (.gate true (.lit (!a)) (.lit (!b)))

theorem label_eq (a b : Bool) : (label a b).eval Empty.elim = (a == b) := by
  cases a <;> cases b <;> rfl

def init (i : Key q r) : Expr Empty :=
  Expr.fold true (fun a => label (X.bit i.1 a) (Y.bit i.2 a)) (List.finRange p)

def cellCode (i : Key q r) : Expr (Key q r) :=
  .gate true (.gate true (.read i)
    (test Prod.mk (X.menu i.1) (Y.menu i.2)))
    (if back then test (fun v u => (u,v)) (Y.menu i.2) (X.menu i.1) else .lit true)

theorem init_eq (i : Key q r) :
    (init X Y i).eval Empty.elim = value (compute X Y back 0) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [init,Expr.all,label_eq,value,RelationCheck.get,compute,at_tabulate,start,List.all_eq_true]

theorem cell_eq (n : Nat) (i : Key q r) :
    (cellCode X Y back i).eval (value (compute X Y back n)) =
      value (compute X Y back (n+1)) i := by
  rw [cellCode,Expr.eval,Expr.eval,Expr.eval,test_eq]
  cases back <;> simp only [if_true,Bool.false_eq_true,if_false,Expr.eval,test_eq,combine,
    value,RelationCheck.get,compute,at_tabulate,RelationCheck.update] <;> rfl

def seed := (pairs q r).map (init X Y)
def sweep := (pairs q r).map (cellCode X Y back)

theorem seed_eq : (seed X Y).map (Expr.eval Empty.elim) = memory (compute X Y back 0) := by
  simp [seed,memory,List.map_map,Function.comp_def,init_eq X Y back]

theorem sweep_eq (n : Nat) :
    (sweep X Y back).map (Expr.eval (value (compute X Y back n))) =
      memory (compute X Y back (n+1)) := by
  simp [sweep,memory,List.map_map,Function.comp_def,cell_eq]

end ATL.Encoding.Listed.Relation.VM
