import ATL.Complexity.EndpointLeaf

/-! The directory is indexed by remaining height, starting at one.
Each live stack cell stores a prefix rank and its current digit.
Returns resume the loop at the next digit. -/
namespace ATL.Complexity.PrefixMachine
open ActiveMenus EndpointLeaf WordPath
variable {q : Nat}

structure Config (q : Nat) where
  row : Row q
  height : Nat
  dir : Nat → Entry
  players : Nat
  mask : Nat → Bool

abbrev Stack := Nat → Nat × Nat
def save (t : Stack) (n b i : Nat) : Stack := fun j => if j = n then (b,i) else t j

inductive PC where
  | down (n b : Nat)
  | loop (n b i : Nat)
  | up (n : Nat)
  | done

structure State where
  pc : PC
  t : Stack
  s : Sink

variable (d : Config q)

def tick : State → State
  | ⟨.down 0 b,t,s⟩ => ⟨.up 0,t,leaf d.row s b⟩
  | ⟨.down (n+1) b,t,s⟩ => ⟨.loop (n+1) b 0,t,s⟩
  | ⟨.loop n b i,t,s⟩ =>
    let x := d.dir n
    if i = x.radix then ⟨.up n,t,s⟩ else
      let v := if d.mask x.player then b*x.radix+i else b
      ⟨.down (n-1) v,save t n b i,s⟩
  | ⟨.up n,t,s⟩ =>
    if n = d.height then ⟨.done,t,s⟩ else
      let z := t (n+1)
      ⟨.loop (n+1) z.1 (z.2+1),t,s⟩
  | z => z

def legal (B : Nat) : State → Prop
  | ⟨.down 0 b,_,s⟩ =>
    b ≤ B ∧ d.row.base+b ≤ B ∧ q ≤ B ∧ s.pos < d.row.ys.size ∧
    d.row.ys.size ≤ B ∧ 0 < s.c.left ∧ s.c.left ≤ d.row.m ∧ d.row.m+s.c.left ≤ B
  | ⟨.down (n+1) b,_,_⟩ => n+1 ≤ B ∧ b ≤ B
  | ⟨.loop n b i,_,_⟩ =>
    let x := d.dir n
    0 < n ∧ n ≤ d.height ∧ d.height ≤ B ∧ b ≤ B ∧ i ≤ x.radix ∧ x.radix ≤ B ∧
    (i ≠ x.radix → x.player < d.players ∧ d.players ≤ B ∧ b*x.radix+i ≤ B)
  | ⟨.up n,t,_⟩ => n ≤ d.height ∧ d.height ≤ B ∧
    (n ≠ d.height → (t (n+1)).1 ≤ B ∧ (t (n+1)).2+1 ≤ B)
  | _ => False

def machine : Machine State := ⟨tick d,legal d,fun z => match z.pc with
  | .done => true
  | _ => false⟩

def Fits : List Entry → Prop
  | [] => True
  | x :: xs => d.dir (xs.length+1) = x ∧ x.player < d.players ∧ Fits xs

structure Bound (B : Nat) : Prop where
  states : q ≤ B
  players : d.players ≤ B
  depth : d.height ≤ B
  banks : 2*d.row.m ≤ B
  offset : d.row.base+d.row.ys.size ≤ B

def cost : List Entry → Nat
  | [] => 1
  | x :: xs => x.radix*(cost xs+2)+2

theorem linear (xs : List Entry) : cost xs+2 ≤ 4*RankStream.visits xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [cost,RankStream.visits,Nat.mul_add 4,Nat.mul_left_comm 4 x.radix]
    have := Nat.mul_le_mul_left x.radix ih
    omega

end ATL.Complexity.PrefixMachine
