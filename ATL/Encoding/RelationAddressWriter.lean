import ATL.Encoding.RelationAddress

/-! Emit one unary lookup instruction from three unary counters.
No multiplication or list indexing is performed by the controller. -/
namespace ATL.Encoding.Listed.Relation.VM.AddressWriter
open Forward Stack

inductive PC where
  | tag | row | width | rewind | rowsBack | col | colsBack | done
  deriving DecidableEq, Repr

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .tag => (.row,{idle with out := .push false})
  | .row => if h.left == some true then
      (.width,{idle with left := .pop,player := .push true}) else (.rowsBack,idle)
  | .width => if h.width == some true then
      (.width,{idle with width := .pop,spent := .push true,out := .push true}) else (.rewind,idle)
  | .rewind => if h.spent.isSome then
      (.rewind,{idle with spent := .pop,width := .push true}) else (.row,idle)
  | .rowsBack => if h.player.isSome then
      (.rowsBack,{idle with player := .pop,left := .push true}) else (.col,idle)
  | .col => if h.right == some true then
      (.col,{idle with right := .pop,action := .push true,out := .push true}) else (.colsBack,idle)
  | .colsBack => if h.action.isSome then
      (.colsBack,{idle with action := .pop,right := .push true}) else (.done,{idle with out := .push false})
  | .done => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def ones (n : Nat) := List.replicate n true
def st (p : PC) (i j r a b c : Nat) (o : Word) : Local.State PC :=
  ⟨p,{uniform [] with
    left := putHeader i [], right := putHeader j [], width := putHeader r []
    player := ones a, action := ones b, spent := ones c, out := o}⟩

theorem widthRun (i j r a c : Nat) (o : Word) :
    Local.run prog (2*r+1) (st .width i j r a 0 c o) =
      st .rewind i j r a 0 c (ones r ++ o) := by
  induction r generalizing c o with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)+1 = 1+(2*r+1)+1 by omega,Local.add,Local.add]
    change Local.run prog 1 (Local.run prog (2*r+1) (st .width i j r a 0 (c+1) (true::o))) = _
    rw [ih,ones,ones,List.replicate_succ',List.append_assoc]
    rfl

theorem copies (i j : Nat) :
    List.replicate (i+j) true = List.replicate i true ++ List.replicate j true := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem rowRun (i j r a : Nat) (o : Word) :
    Local.run prog ((2*r+4)*i+1) (st .row i j r a 0 0 o) =
      st .rowsBack i j r a 0 0 (ones (i*r) ++ o) := by
  induction i generalizing a o with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ i ih =>
    rw [Nat.mul_succ,show (2*r+4)*i+(2*r+4)+1 = 1+(2*r+1)+1+((2*r+4)*i+1)+1 by omega,
      Local.add,Local.add,Local.add prog (1+(2*r+1)) 1,Local.add prog 1 (2*r+1)]
    change Local.run prog 1 (Local.run prog ((2*r+4)*i+1)
      (Local.run prog 1 (Local.run prog (2*r+1) (st .width i j r (a+1) 0 0 o)))) = _
    rw [widthRun]
    change Local.run prog 1 (Local.run prog ((2*r+4)*i+1)
      (st .row i j r (a+1) 0 0 (ones r ++ o))) = _
    rw [ih,Nat.succ_mul,ones,ones,ones,copies,List.append_assoc]
    rfl

theorem colRun (i j r b : Nat) (o : Word) :
    Local.run prog (2*j+1) (st .col i j r 0 b 0 o) =
      st .colsBack i j r 0 b 0 (ones j ++ o) := by
  induction j generalizing b o with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)+1 = 1+(2*j+1)+1 by omega,Local.add,Local.add]
    change Local.run prog 1 (Local.run prog (2*j+1) (st .col i j r 0 (b+1) 0 (true::o))) = _
    rw [ih,ones,ones,List.replicate_succ',List.append_assoc]
    rfl

theorem header (n : Nat) : putHeader n [] = ones n ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putHeader,ih]; rfl

variable {q r : Nat}

def time (i : Key q r) := (2*r+4)*i.1.val + 2*i.2.val + 5

def ready (p : PC) (i : Key q r) (o : Word) :=
  st p i.1.val i.2.val r 0 0 0 o

theorem first (i : Key q r) (o : Word) :
    Local.run prog (time i) (ready .tag i o) =
      ready .done i (((Expr.read i).bits addr).reverse ++ o) ∧
    ∀ n, prog.final (Local.run prog n (ready .tag i o)).pc = true ↔ time i ≤ n := by
  let a := i.1.val
  let b := i.2.val
  have g : Local.run prog (1+((2*r+4)*a+1)+1+(2*b+1)) (ready .tag i o) =
      ready .colsBack i (ones b ++ (ones (a*r) ++ false::o)) := by
    rw [Local.add,Local.add prog (1+((2*r+4)*a+1)) 1,Local.add prog 1 ((2*r+4)*a+1)]
    change Local.run prog (2*b+1) (Local.run prog 1
      (Local.run prog ((2*r+4)*a+1) (st .row a b r 0 0 0 (false::o)))) = _
    rw [rowRun]
    exact colRun a b r 0 _
  rw [Expr.bits,rowMajor,header,List.reverse_cons,List.reverse_append,
    show (ones (i.1.val*r+i.2.val)).reverse = ones b ++ ones (a*r) by
      unfold ones a b
      rw [copies,List.reverse_append,List.reverse_replicate,List.reverse_replicate]]
  simp only [List.append_assoc]
  rw [show time i = 1+((2*r+4)*a+1)+1+(2*b+1)+1 by unfold time a b; omega]
  exact Local.halt prog g rfl rfl rfl

theorem physical (i : Key q r) (o : Word) :
    let m := Local.install (ready .tag i o)
    Local.after prog (2*time i) m =
      Local.install (ready .done i (((Expr.read i).bits addr).reverse ++ o)) ∧
    ∀ n, Local.stopped prog (Local.after prog n m).phase = true ↔ 2*time i ≤ n :=
  Local.physical prog (first i o)

end ATL.Encoding.Listed.Relation.VM.AddressWriter
