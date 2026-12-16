import ATL.Complexity.EndpointPair

/-! A leaf consumes one successor position even when the guard
redirects the edge. The rank list is a specification for the trace. -/
namespace ATL.Complexity.EndpointLeaf
open EndpointPair ActiveMenus RankStream
variable {q : Nat}

structure Row (q : Nat) where
  m : Nat
  base : Nat
  src : Fin q
  keep : Bool
  ys : Array (Fin q)

structure Sink where
  c : Cursor
  pos : Nat

variable (d : Row q)
def target (i : Nat) := if d.keep then (d.ys[i]?.getD d.src).val else d.src.val

def leaf (s : Sink) (b : Nat) : Sink :=
  let v := d.base+b
  ⟨push d.m s.c (d.src.val,v) (v,target d s.pos),s.pos+1⟩

def scatter (s : Sink) : List Nat → Sink
  | [] => s
  | b :: bs => scatter (leaf d s b) bs

theorem append (s : Sink) (bs cs : List Nat) :
    scatter d s (bs ++ cs) = scatter d (scatter d s bs) cs := by
  induction bs generalizing s <;> simp [scatter, *]

theorem counts (s : Sink) (bs : List Nat) :
    (scatter d s bs).pos = s.pos+bs.length ∧
    (scatter d s bs).c.left = s.c.left-bs.length := by
  induction bs generalizing s with
  | nil => simp [scatter]
  | cons b bs ih =>
    rw [scatter,(ih _).1,(ih _).2]
    simp only [leaf,push,List.length_cons]
    omega

theorem writes (s : Sink) (bs : List Nat) :
    (scatter d s bs).c = fill d.m s.c (bs.map fun i => (d.src.val,d.base+i))
      (bs.mapIdx fun i n => (d.base+n,target d (s.pos+i))) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [scatter,ih,List.map_cons,List.mapIdx_cons,fill]
    simp only [leaf,Nat.add_zero,← Nat.add_assoc,Nat.add_right_comm s.pos 1]

theorem length (a : Nat → Bool) (xs : List Entry) (b : Nat) :
    (ranks a xs b).length = volume xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [ranks]
    suffices ∀ ds : List (Fin x.radix),
        (ds.flatMap fun i => ranks a xs (child (a x.player) x.radix b i)).length =
        ds.length * volume xs by
      rw [this,List.length_finRange]
      rfl
    intro ds
    induction ds <;> simp only [List.flatMap_cons,List.flatMap_nil,List.length_nil,List.length_cons,List.length_append, *,Nat.succ_mul,Nat.zero_mul,Nat.add_comm]

end ATL.Complexity.EndpointLeaf
