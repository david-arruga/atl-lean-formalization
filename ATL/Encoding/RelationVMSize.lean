import ATL.Encoding.RelationExecution

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck

variable {α S T : Type} {q r p B : Nat}

def Fits (xs : Menu S) (B : Nat) := xs.length ≤ B ∧ ∀ x ∈ xs, x.length ≤ B

def layer (B n : Nat) := 1+B*(n+1)
def matchBound (B : Nat) := layer B (layer B (layer B (layer B 1)))
def nodeBound (B : Nat) := 1+B*8+3+2*matchBound B

theorem layerBound {β : Type} (both : Bool) (f : β → Expr α) (xs : List β)
    (len : xs.length ≤ B) (n : Nat) (h : ∀ x ∈ xs, (f x).nodes ≤ n) :
    (Expr.fold both f xs).nodes ≤ layer B n :=
  Nat.le_trans (Expr.foldBound both f xs n h) (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)

theorem testBound (f : S → T → α) (xs : Menu S) (ys : Menu T) (hx : Fits xs B) (hy : Fits ys B) :
    (test f xs ys).nodes ≤ matchBound B := by
  unfold test matchBound
  apply layerBound _ _ _ hx.1
  intro x a
  apply layerBound _ _ _ hy.1
  intro y b
  apply layerBound _ _ _ (hy.2 y b)
  intro v _
  apply layerBound _ _ _ (hx.2 x a)
  intro u _
  exact Nat.le_refl _

variable (X : Table q p) (Y : Table r p) (back : Bool)

theorem initBound (hp : p ≤ B) (i : Key q r) : (init X Y i).nodes ≤ nodeBound B := by
  have h : (init X Y i).nodes ≤ layer B 7 := by
    apply layerBound _ _ _ (by simpa)
    intro a _
    exact Nat.le_refl _
  unfold layer at h
  unfold nodeBound
  omega

theorem cellBound (hx : ∀ s, Fits (X.menu s) B) (hy : ∀ t, Fits (Y.menu t) B) (i : Key q r) :
    (cellCode X Y back i).nodes ≤ nodeBound B := by
  have a := testBound Prod.mk _ _ (hx i.1) (hy i.2)
  have b := testBound (fun v u => (u,v)) _ _ (hy i.2) (hx i.1)
  cases back <;> simp only [cellCode,if_true,Bool.false_eq_true,if_false,Expr.nodes,nodeBound] <;> omega

theorem stageSize (addr : α → Nat) (xs : List (Expr α)) (n : Nat) :
    (stage addr xs).length ≤ ticks addr xs n := by
  have a : (emitAll addr xs).length ≤ emitTime addr xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [show emitAll addr (x::xs) = (x.bits addr ++ emit) ++ emitAll addr xs from rfl,
        List.length_append,List.length_append]
      exact Nat.add_le_add (Nat.add_le_add_right (x.size addr) 4) ih
  rw [stage,List.length_append,show barrier.length = 4 from rfl,ticks]
  omega

def stageCost (B : Nat) :=
  B*B*((2*(B*B)+6)*nodeBound B+4)+(B*B+B*B+6)

theorem stageBound (addr : α → Nat) (xs : List (Expr α)) (n : Nat)
    (cap : ∀ i, addr i < B*B) (hn : n ≤ B*B) (len : xs.length ≤ B*B)
    (h : ∀ x ∈ xs, x.nodes ≤ nodeBound B) : ticks addr xs n ≤ stageCost B := by
  let c := (2*(B*B)+6)*nodeBound B+4
  have a : emitTime addr xs ≤ xs.length*c := by
    clear len
    induction xs with
    | nil => simp [emitTime]
    | cons x xs ih =>
      have t := Nat.le_trans (x.bound addr _ cap) (Nat.mul_le_mul_left _ (h x (by simp)))
      have g := ih (fun y e => h y (by simp [e]))
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (Nat.add_le_add_right t 4) g
  exact Nat.add_le_add (Nat.le_trans a (Nat.mul_le_mul_right c len))
    (Nat.add_le_add_right (Nat.add_le_add hn len) 6)

end ATL.Encoding.Listed.Relation.VM
