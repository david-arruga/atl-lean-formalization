import ATL.Encoding.ArrivalCommonHeader

/-! Copy the start index and the entire reference directory. The state
width is retained while the key width is consumed and restored once per
reference, then removed before the first dictionary call. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer

theorem point (x s o : Word) (k p q w u i : Nat) :
    Local.run prog (x.length+1) (st .point (x ++ s) o k p q w u x.length i 0) =
      st .refs s (x.reverse ++ o) k p q w u 0 (i+x.length) 0 := by
  induction x generalizing o i with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,Local.run,List.reverse_cons,List.append_assoc,
      show i+(x.length+1) = i+1+x.length by omega]
    exact ih (b::o) (i+1)

theorem copy (x s o : Word) (k p q u v i : Nat) :
    Local.run prog (x.length+1) (st .copy (x ++ s) o k p q x.length u 0 v i) =
      st .reset s (x.reverse ++ o) k p q 0 u 0 v (i+x.length) := by
  induction x generalizing o i with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,Local.run,List.reverse_cons,List.append_assoc,
      show i+(x.length+1) = i+1+x.length by omega]
    exact ih (b::o) (i+1)

theorem reset (s o : Word) (k p q u v n i : Nat) :
    Local.run prog (n+1) (st .reset s o k p q i u 0 v n) =
      st .refs s o k p q (i+n) u 0 v 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Local.run,show i+(n+1) = i+1+n by omega]
    exact ih (i+1)

def refCost (n w : Nat) := n * (1+(w+1)+(w+1)) + 1

theorem refs {u q : Nat} (f : Fin u → Fin q) (is : List (Fin u)) (s o : Word)
    (k p v : Nat) :
    let w := indexWidth q
    let x := is.flatMap fun i => (Field.dest q).bits (f i)
    Local.run prog (refCost is.length w) (st .refs (x ++ s) o k p q w is.length 0 v 0) =
      st .clear s (x.reverse ++ o) k p q w 0 0 v 0 := by
  dsimp only
  induction is generalizing o with
  | nil => rw [refCost,List.length_nil,Nat.zero_mul]; rfl
  | cons i is ih =>
    let x := (Field.dest q).bits (f i)
    let y := is.flatMap fun j => (Field.dest q).bits (f j)
    have hx : x.length = indexWidth q := by simp [x,Field.dest,Block.index,putIndex_length]
    have c := copy x (y ++ s) o k p q is.length v 0
    rw [Nat.zero_add,hx] at c
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,refCost,Nat.succ_mul,
      Nat.add_comm (is.length * _),Nat.add_assoc,← refCost,Local.add,
      Local.add prog (1+_),Local.add prog 1,
      show Local.run prog 1
        (st .refs (x ++ (y ++ s)) o k p q (indexWidth q) (is.length+1) 0 v 0) =
        st .copy (x ++ (y ++ s)) o k p q (indexWidth q) is.length 0 v 0 by rfl,
      c,reset,Nat.zero_add,ih,List.reverse_append,List.append_assoc]

theorem clear (s o : Word) (k p q w v : Nat) :
    Local.run prog (w+1) (st .clear s o k p q w 0 0 v 0) =
      st .restore s o k p q 0 0 0 v 0 := by
  induction w with
  | zero => rfl
  | succ w ih => rw [Local.run]; exact ih

theorem restore (s o : Word) (k p q v i : Nat) :
    Local.run prog (v+1) (st .restore s o k p q i 0 0 v 0) =
      st .dispatch s o k p q (i+v) 0 0 0 0 := by
  induction v generalizing i with
  | zero => rfl
  | succ v ih =>
    rw [Local.run,show i+(v+1) = i+1+v by omega]
    exact ih (i+1)

def preamble (d : Bare.Table) :=
  headers d.players.val d.atoms.val d.states.val d.keys.val ++
  (Field.dest d.states.val).bits d.start ++ (Shared.refs d.states.val d.keys.val).bits d.ref

def setup (k p u q : Nat) :=
  headCost k p u q + ((indexWidth u+1) + (refCost u (indexWidth q) +
    ((indexWidth q+1) + (indexWidth u+1))))

theorem prepare (d : Bare.Table) (s : Word) :
    let k := d.players.val
    let p := d.atoms.val
    let u := d.states.val
    let q := d.keys.val
    Local.run prog (setup k p u q) (boot (preamble d ++ s)) =
      atRow .dispatch k p u q s [] (preamble d).reverse := by
  intro k p u q
  let h := headers k p u q
  let x := (Field.dest u).bits d.start
  let y := (Shared.refs u q).bits d.ref
  have a := point x (y ++ s) h.reverse k p q (indexWidth q) u 0
  rw [Nat.zero_add,show x.length = indexWidth u by
    simp [x,Field.dest,Block.index,putIndex_length]] at a
  have b := refs d.ref (List.finRange u) s (x.reverse ++ h.reverse) k p (indexWidth u)
  dsimp only at b
  rw [List.length_finRange] at b
  change Local.run prog _ (boot (h ++ x ++ y ++ s)) =
    atRow .dispatch k p u q s [] (h ++ x ++ y).reverse
  rw [setup,List.append_assoc,List.append_assoc,Local.add,
    header _ _ _ _ _ d.states.property d.keys.property,Local.add,a,Local.add]
  change Local.run prog _ (Local.run prog (refCost u (indexWidth q))
    (st .refs (y ++ s) (x.reverse ++ h.reverse) k p q (indexWidth q) u 0 (indexWidth u) 0)) = _
  rw [show Local.run prog (refCost u (indexWidth q))
    (st .refs (y ++ s) (x.reverse ++ h.reverse) k p q (indexWidth q) u 0 (indexWidth u) 0) =
      st .clear s (y.reverse ++ (x.reverse ++ h.reverse)) k p q (indexWidth q) 0 0 (indexWidth u) 0
        from b,Local.add,clear,restore,Nat.zero_add,List.reverse_append,List.reverse_append]
  rfl

end ATL.Encoding.Listed.Forward.Common.Writer
