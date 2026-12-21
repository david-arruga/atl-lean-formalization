import ATL.Encoding.RelationSeedRows

namespace ATL.Encoding.Listed.Relation.VM.Seed
open Forward Stack RelationCheck

def load (q r : Nat) (x y o : Word) (p b : Nat) : Local.State PC :=
  ⟨.width,hold ⟨q,r,0,0,[],[]⟩ {uniform [] with
    left := x,right := y,out := o,hits := unary p,menu := putHeader b []}⟩

def launch (q r p : Nat) (x y o : Word) : Local.State PC :=
  ⟨.start,hold ⟨q,r,0,0,[],[]⟩ {uniform [] with
    left := x,right := y,out := o,hits := unary p}⟩

theorem widthRun (q r : Nat) (x y o : Word) (p b : Nat) :
    Local.run prog (p+1) (load q r x y o p b) =
      st .row ⟨q,r,0,0,[],[]⟩ (b+p) x y o := by
  induction p generalizing b with
  | zero => rfl
  | succ p ih =>
    rw [show b+p.succ = b+1+p by omega]
    exact ih (b+1)

theorem setup (q r p : Nat) (x y o : Word) :
    Local.run prog (p+2) (launch q r p x y o) =
      st .row ⟨q,r,0,0,[],[]⟩ p x y o := by
  have g := widthRun q r x y o p 0
  rw [Nat.zero_add] at g
  exact g

variable {q r p : Nat} (X : Table q p) (Y : Table r p)

def dense := fields X (List.finRange q)

theorem resetX (y o : Word) :
    Local.run prog (resetTime q p)
      (st .row ⟨0,r,q,0,(dense X).reverse,[]⟩ p [] y o) =
    st (.barrier 0) ⟨q,r,0,0,[],[]⟩ p (dense X) y o := by
  let f : Frame := ⟨0,r,0,0,[],[]⟩
  have g := rewindX {f with i := q} p [] y o (dense X).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show (dense X).length = q*p by simp [dense]] at g
  have h := countX f p (dense X) y o 0 q
  rw [Nat.zero_add] at h
  rw [resetTime,Local.run]
  exact join g h

def time (q r p : Nat) := (p+2) + q*rowTime r p + resetTime q p + 4

def result (o : Word) :=
  st .done ⟨q,r,0,0,[],[]⟩ p (dense X) (dense Y) ((startBits X Y).reverse ++ o)

theorem first (o : Word) :
    let a := launch q r p (dense X) (dense Y) o
    Local.run prog (time q r p) a = result X Y o ∧
    ∀ j, prog.final (Local.run prog j a).pc = true ↔ time q r p ≤ j := by
  have g := rows X Y 0 [] (List.finRange q) (List.finRange r) [] [] o
  simp only [body_eq,List.append_nil,Nat.zero_add,List.length_finRange] at g
  let b := (emitAll Empty.elim (seed X Y)).reverse ++ o
  have h := join (join (setup q r p (dense X) (dense Y) o) g) (resetX (r := r) X (dense Y) b)
  have f : Local.run prog 3
      (st (.barrier 0) ⟨q,r,0,0,[],[]⟩ p (dense X) (dense Y) b) =
      st (.barrier 3) ⟨q,r,0,0,[],[]⟩ p (dense X) (dense Y) (true::true::true::b) := rfl
  unfold result startBits stage
  rw [List.reverse_append,List.append_assoc]
  exact Local.halt prog (join h f) rfl rfl rfl

theorem physical (o : Word) :
    let a := Local.install (launch q r p (dense X) (dense Y) o)
    Local.after prog (2*time q r p) a = Local.install (result X Y o) ∧
    ∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ 2*time q r p ≤ j :=
  Local.physical prog (first X Y o)

end ATL.Encoding.Listed.Relation.VM.Seed
