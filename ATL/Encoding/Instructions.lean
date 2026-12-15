import ATL.Encoding.GameBounds

/-! Read the existing prefix payload as instructions. Pushing them onto a
list makes the right operand execute first. No syntax tree is built by load. -/
namespace ATL.Encoding.Instructions

inductive Op (k p : Nat) where
  | atom (a : Fin p)
  | neg
  | disj
  | next (v : Vector Bool k)
  | always (v : Vector Bool k)
  | until (v : Vector Bool k)
  deriving DecidableEq

variable {k p : Nat}

def put : Op k p → Word → Word
  | .atom a, w => false :: false :: false :: putIndex a w
  | .neg, w => false :: false :: true :: w
  | .disj, w => false :: true :: false :: w
  | .next c, w => false :: true :: true :: (c.toList ++ w)
  | .always c, w => true :: false :: false :: (c.toList ++ w)
  | .until c, w => true :: false :: true :: (c.toList ++ w)

def read (k p : Nat) : Word → Option (Op k p × Word)
  | false :: false :: false :: w => (readIndex p w).map fun v => (.atom v.1,v.2)
  | false :: false :: true :: w => some (.neg,w)
  | false :: true :: false :: w => some (.disj,w)
  | false :: true :: true :: w => (readMask k w).map fun v => (.next v.1,v.2)
  | true :: false :: false :: w => (readMask k w).map fun v => (.always v.1,v.2)
  | true :: false :: true :: w => (readMask k w).map fun v => (.until v.1,v.2)
  | _ => none

theorem read_put (op : Op k p) (w : Word) : read k p (put op w) = some (op,w) := by
  cases op <;> simp [put,read,readMask_append,readIndex_putIndex]

def code : InputFormula k p → List (Op k p)
  | .atom a => [.atom a]
  | .neg f => .neg :: code f
  | .disj f g => .disj :: (code f ++ code g)
  | .next c f => .next c :: code f
  | .always c f => .always c :: code f
  | .until c f g => .until c :: (code f ++ code g)

theorem code_length (f : InputFormula k p) : (code f).length = f.decode.nodeCount := by
  induction f <;> simp [code,InputFormula.decode,Formula.nodeCount, *]

theorem same_bits (f : InputFormula k p) (w : Word) :
    (code f).foldr put w = putTree f w := by
  induction f generalizing w <;> simp [code,put,putTree,List.foldr_append, *]

def collect (k p : Nat) : Nat → Word → List (Op k p) → Option (List (Op k p))
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | n+1, b :: w, acc => do
    let (op,r) ← read k p (b :: w)
    collect k p n r (op :: acc)

theorem collect_step (n : Nat) (op : Op k p) (w : Word) (acc : List (Op k p)) :
    collect k p (n+1) (put op w) acc = collect k p n w (op :: acc) := by
  cases op <;> simp [put,collect,read,readMask_append,readIndex_putIndex]

theorem collect_code (ops : List (Op k p)) (acc : List (Op k p)) (n : Nat)
    (le : ops.length ≤ n) :
    collect k p n (ops.foldr put []) acc = some (ops.reverse ++ acc) := by
  induction ops generalizing n acc with
  | nil => simp [collect]
  | cons op ops ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      rw [List.foldr_cons,collect_step,ih _ _ (by simpa using le)]
      simp

def load (k p : Nat) (w : Word) := collect k p (w.length / 3) w []

theorem load_tree (f : InputFormula k p) :
    load k p (putTree f []) = some (code f).reverse := by
  have fit : (code f).length ≤ (putTree f []).length / 3 := by
    rw [code_length,putTree_length]
    have := nodes_le_payload f (indexWidth p)
    omega
  unfold load
  simpa only [same_bits,List.append_nil] using collect_code (code f) [] _ fit

end ATL.Encoding.Instructions
