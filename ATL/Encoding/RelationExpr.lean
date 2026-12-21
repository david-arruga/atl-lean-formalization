import ATL.Encoding.RelationVM

namespace ATL.Encoding.Listed.Relation.VM
variable {α β : Type}

inductive Expr (α : Type) where
  | lit (b : Bool)
  | read (key : α)
  | gate (both : Bool) (x y : Expr α)
  deriving Repr

namespace Expr

def eval (f : α → Bool) : Expr α → Bool
  | .lit b => b
  | .read i => f i
  | .gate k x y => combine k (eval f x) (eval f y)

def bits (addr : α → Nat) : Expr α → Word
  | .lit b => [true,false,b]
  | .read i => false::putHeader (addr i) []
  | .gate k x y => bits addr x ++ (bits addr y ++ [true,true,false,k])

def time (addr : α → Nat) : Expr α → Nat
  | .lit _ => 3
  | .read i => 2*addr i+3
  | .gate _ x y => time addr x+time addr y+6

def nodes : Expr α → Nat
  | .lit _ | .read _ => 1
  | .gate _ x y => nodes x+nodes y+1

theorem size (addr : α → Nat) (x : Expr α) : (bits addr x).length ≤ time addr x := by
  induction x <;> simp only [bits,time,List.length_append,List.length_cons,List.length_nil,
    putHeader_length] <;> omega

theorem bound (addr : α → Nat) (D : Nat) (cap : ∀ i, addr i < D) (x : Expr α) :
    time addr x ≤ (2*D+6)*nodes x := by
  induction x with
  | lit => simp [time,nodes]
  | read i => simp only [time,nodes,Nat.mul_one]; have := cap i; omega
  | gate k x y ih jh => rw [time,nodes,Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega

theorem gateRun (k a b : Bool) (w d o v : Word) :
    run 6 (ready (true::true::false::k::w) d o (b::a::v)) =
      ready w d o (combine k a b::v) := by
  let s := state (.pop k b) w d [] o (a::v)
  have f : run 4 (ready (true::true::false::k::w) d o (b::a::v)) = s := rfl
  have g : run 2 s = ready w d o (combine k a b::v) := rfl
  exact join f g

theorem execute (addr : α → Nat) (f : α → Bool) (d : Word) (h : ∀ i, d[addr i]? = some (f i))
    (x : Expr α) (w o v : Word) :
    run (time addr x) (ready (bits addr x ++ w) d o v) = ready w d o (eval f x::v) := by
  induction x generalizing w v with
  | lit b => rfl
  | read i =>
    rw [bits,List.cons_append,← putHeader_append,List.nil_append]
    exact lookup w d o v _ _ (h i)
  | gate k x y ih jh =>
    rw [bits,time,eval,List.append_assoc,List.append_assoc]
    let u := [true,true,false,k] ++ w
    have g : run 6 (ready u d o (eval f y :: eval f x :: v)) =
        ready w d o (combine k (eval f x) (eval f y)::v) := gateRun ..
    exact join (join (ih (bits addr y ++ u) v) (jh u (eval f x::v))) g

def fold (both : Bool) (f : β → Expr α) : List β → Expr α
  | [] => .lit both
  | x::xs => .gate both (f x) (fold both f xs)

theorem all (f : β → Expr α) (v : α → Bool) (xs : List β) :
    eval v (fold true f xs) = true ↔ ∀ x ∈ xs, eval v (f x) = true := by
  induction xs <;> simp [eval,fold,combine, *]

theorem any (f : β → Expr α) (v : α → Bool) (xs : List β) :
    eval v (fold false f xs) = true ↔ ∃ x ∈ xs, eval v (f x) = true := by
  induction xs <;> simp [eval,fold,combine, *]

theorem foldBound (both : Bool) (f : β → Expr α) (xs : List β) (B : Nat)
    (h : ∀ x ∈ xs, nodes (f x) ≤ B) :
    nodes (fold both f xs) ≤ 1+xs.length*(B+1) := by
  induction xs with
  | nil => simp [fold,nodes]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y e => h y (by simp [e])
    rw [fold,nodes,List.length_cons,Nat.succ_mul]
    omega

end Expr
end ATL.Encoding.Listed.Relation.VM
