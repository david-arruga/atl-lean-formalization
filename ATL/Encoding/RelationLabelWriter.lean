import ATL.Encoding.RelationExecution

/-! Write one initialization cell from two aligned label fields.
The width is a terminated unary counter. The input cursors and width
are restored and the program accumulates in reverse order. -/
namespace ATL.Encoding.Listed.Relation.VM.LabelWriter
open Forward Stack

inductive PC where
  | read
  | pair (a b : Bool) (i : Fin 24)
  | unit (i : Fin 3)
  | restore
  | conj (i : Fin 4)
  | store (i : Fin 4)
  | done
  deriving DecidableEq, Repr

def chunk (a b : Bool) := (label a b).bits Empty.elim
def unitBits : Word := [true,false,true]
def andBits : Word := [true,true,false,true]

def send {n : Nat} (w : Word) (i : Fin n) (next : Fin n → PC) (k : PC) : PC × Bank Op :=
  (if h : i.val+1 < n then next ⟨i.val+1,h⟩ else k,
    {idle with out := .push (w[i.val]?.getD false)})

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .read =>
    if h.menu == some true then
      let a := h.left.getD false
      let b := h.right.getD false
      (.pair a b 0,{idle with menu := .pop,left := .pop,right := .pop,width := .push a,spent := .push b})
    else (.unit 0,idle)
  | .pair a b i => send (chunk a b) i (.pair a b) .read
  | .unit i => send unitBits i .unit .restore
  | .restore => match h.width with
    | none => (.store 0,idle)
    | some a => (.conj 0,{idle with menu := .push true,left := .push a,right := .push (h.spent.getD false),width := .pop,spent := .pop})
  | .conj i => send andBits i .conj .restore
  | .store i => send emit i .store .done
  | .done => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def atPC (p : PC) (n : Nat) (l r u v o : Word) : Local.State PC :=
  ⟨p,{uniform [] with menu := putHeader n [],left := l,right := r,width := u,spent := v,out := o}⟩

theorem pairRun (n : Nat) (l r u v o : Word) (a b : Bool) :
    Local.run prog 25 (atPC .read (n+1) (a::l) (b::r) u v o) =
      atPC .read n l r (a::u) (b::v) ((chunk a b).reverse ++ o) := by
  let st := fun (i : Fin 24) (o : Word) => atPC (.pair a b i) n l r (a::u) (b::v) o
  have h0 (o : Word) : Local.run prog 4 (st 0 o) =
      st 4 ((((chunk a b).drop 0).take 4).reverse ++ o) := rfl
  have h4 (o : Word) : Local.run prog 4 (st 4 o) =
      st 8 ((((chunk a b).drop 4).take 4).reverse ++ o) := rfl
  have h8 (o : Word) : Local.run prog 4 (st 8 o) =
      st 12 ((((chunk a b).drop 8).take 4).reverse ++ o) := rfl
  have h12 (o : Word) : Local.run prog 4 (st 12 o) =
      st 16 ((((chunk a b).drop 12).take 4).reverse ++ o) := rfl
  have h16 (o : Word) : Local.run prog 4 (st 16 o) =
      st 20 ((((chunk a b).drop 16).take 4).reverse ++ o) := rfl
  have h20 (o : Word) : Local.run prog 4 (st 20 o) =
      atPC .read n l r (a::u) (b::v) ((((chunk a b).drop 20).take 4).reverse ++ o) := rfl
  change Local.run prog (4+4+4+4+4+4) (st 0 o) = _
  rw [Local.add,Local.add,Local.add,Local.add,Local.add,
    h0,h4,h8,h12,h16,h20]
  rfl

theorem restoreRun (n : Nat) (l r u v o : Word) (a b : Bool) :
    Local.run prog 5 (atPC .restore n l r (a::u) (b::v) o) =
      atPC .restore (n+1) (a::l) (b::r) u v (andBits.reverse ++ o) := by
  rfl

variable {α : Type} (a b : α → Bool)

def circuit (xs : List α) :=
  (Expr.fold true (fun i => label (a i) (b i)) xs).bits Empty.elim

theorem body (xs : List α) (l r u v o : Word) :
    Local.run prog (30*xs.length+4)
      (atPC .read xs.length (xs.map a ++ l) (xs.map b ++ r) u v o) =
      atPC .restore xs.length (xs.map a ++ l) (xs.map b ++ r) u v
        ((circuit a b xs).reverse ++ o) := by
  induction xs generalizing u v o with
  | nil => rfl
  | cons i xs ih =>
    have e : circuit a b (i::xs) =
        chunk (a i) (b i) ++ (circuit a b xs ++ andBits) := rfl
    simp only [List.length_cons,List.map_cons,List.cons_append,e,List.reverse_append,
      List.append_assoc]
    rw [show 30*(xs.length+1)+4 = 25+(30*xs.length+4)+5 by omega]
    rw [Local.add,Local.add, pairRun,ih,restoreRun]

def start (xs : List α) (l r o : Word) :=
  atPC .read xs.length (xs.map a ++ l) (xs.map b ++ r) [] [] o

def finish (xs : List α) (l r o : Word) :=
  atPC .done xs.length (xs.map a ++ l) (xs.map b ++ r) [] []
    ((circuit a b xs ++ emit).reverse ++ o)

theorem first (xs : List α) (l r o : Word) :
    Local.run prog (30*xs.length+9) (start a b xs l r o) = finish a b xs l r o ∧
    ∀ n, prog.final (Local.run prog n (start a b xs l r o)).pc = true ↔ 30*xs.length+9 ≤ n := by
  let mid := atPC (.store 3) xs.length (xs.map a ++ l) (xs.map b ++ r) [] []
    (true::true::true::((circuit a b xs).reverse ++ o))
  have g : Local.run prog (30*xs.length+4+4) (start a b xs l r o) = mid := by
    unfold start
    rw [Local.add,body]
    rfl
  unfold finish
  rw [List.reverse_append,List.append_assoc]
  exact Local.halt prog g rfl rfl rfl

open RelationCheck

theorem physical {q r p : Nat} (X : Table q p) (Y : Table r p) (i : Key q r) (s t o : Word) :
    let l := (List.finRange p).map (X.bit i.1) ++ s
    let h := (List.finRange p).map (Y.bit i.2) ++ t
    let m := Local.install (atPC .read p l h [] [] o)
    Local.after prog (2*(30*p+9)) m =
      Local.install (atPC .done p l h [] [] (((init X Y i).bits Empty.elim ++ emit).reverse ++ o)) ∧
    ∀ n, Local.stopped prog (Local.after prog n m).phase = true ↔ 2*(30*p+9) ≤ n := by
  have g := Local.physical prog (first (X.bit i.1) (Y.bit i.2) (List.finRange p) s t o)
  simp only [start,finish,List.length_finRange] at g
  exact g

end ATL.Encoding.Listed.Relation.VM.LabelWriter
