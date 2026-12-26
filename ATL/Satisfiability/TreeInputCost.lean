import ATL.Satisfiability.TreeSetup

/-! Counted projection and signed states for the executable pair solver.
Use suffix accumulators to avoid copying left subtrees' lists. Read a node
or list constructor and write a node, pair or cons at unit cost. Indices
and pointers are words here, including equality of two input names. -/
namespace ATL.TreeAutomaton.Eval.Prepare
open AlternatingTree
variable {n p r : Nat}

/-- Visit the right subtree first, leaving its full output as the suffix
of the left traversal. The result is in original occurrence order. -/
def atoms : InputFormula n p → List (Fin p) → Bill (List (Fin p))
  | .atom a, ys => ⟨a :: ys,2⟩
  | .neg f, ys | .next _ f, ys | .always _ f, ys =>
    let t := atoms f ys
    ⟨t.out,t.probes + 1⟩
  | .disj f g, ys | .until _ f g, ys =>
    let t := atoms g ys
    let u := atoms f t.out
    ⟨u.out,u.probes + t.probes + 1⟩

theorem atoms_out (f : InputFormula n p) (ys : List (Fin p)) :
    (atoms f ys).out = ids f ++ ys := by
  unfold ids
  induction f generalizing ys <;>
    simp [atoms,InputFormula.decode,occurrences,List.append_assoc, *]

theorem atoms_le (f : InputFormula n p) (ys : List (Fin p)) :
    (atoms f ys).probes ≤ 2 * f.decode.nodeCount := by
  induction f generalizing ys with
  | atom a => exact Nat.le_refl _
  | neg g ih | next _ g ih | always _ g ih =>
    have := ih ys
    simp only [atoms,InputFormula.decode,Formula.nodeCount]
    omega
  | disj g h ih jh | «until» _ g h ih jh =>
    have := ih (atoms h ys).out
    have := jh ys
    simp only [atoms,InputFormula.decode,Formula.nodeCount]
    omega

/-- At each cons charge one read, one comparison and a slot for updating
the optional offset. The empty test costs one. Stop on the first hit. -/
def seek (a : Fin p) : List (Fin p) → Bill (Option Nat)
  | [] => ⟨none,1⟩
  | x :: xs =>
    if x == a then ⟨some 0,3⟩ else
      let r := seek a xs
      ⟨r.out.map Nat.succ,r.probes + 3⟩

theorem seek_out (a : Fin p) (xs : List (Fin p)) :
    (seek a xs).out = if a ∈ xs then some (xs.idxOf a) else none := by
  induction xs with
  | nil => simp [seek]
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp [seek]
    · have h' : (x == a) = false := by simp [h]
      by_cases m : a ∈ xs <;>
        simp [seek,h',Ne.symm h,List.idxOf_cons,ih,m]

theorem seek_le (a : Fin p) (xs : List (Fin p)) :
    (seek a xs).probes ≤ 3 * xs.length + 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [seek,List.length_cons]
    split <;> dsimp only <;> omega

/-- An absent atom receives index zero, as for `slot`. The bound proof
uses the input's occurrence list, which is not recomputed at runtime. -/
theorem offset (f : InputFormula n p) (xs : List (Fin p)) (e : xs = ids f) (a : Fin p) :
    (seek a xs).out.getD 0 = (slot f a).val := by
  subst xs
  rw [seek_out]
  by_cases h : a ∈ ids f <;> simp [h,slot]

def address (f : InputFormula n p) (xs : List (Fin p)) (e : xs = ids f) (a : Fin p) :
    Bill (Fin (ids f).length) :=
  let t := seek a xs
  ⟨⟨t.out.getD 0,by rw [show t.out.getD 0 = _ from offset f xs e a]; exact (slot f a).isLt⟩,
    t.probes + 1⟩

theorem address_out (f : InputFormula n p) (xs : List (Fin p)) (e : xs = ids f) (a : Fin p) :
    (address f xs e a).out = slot f a := Fin.ext (offset f xs e a)

theorem address_le (f : InputFormula n p) (xs : List (Fin p)) (e : xs = ids f) (a : Fin p) :
    (address f xs e a).probes ≤ 3 * f.decode.nodeCount + 2 := by
  have b := seek_le a xs
  have h := ids_bound f
  simp only [address]
  subst xs
  omega

/-- One read and one write per node. The original coalition masks are
shared and atom addresses are charged at each occurrence. -/
def remap (i : Fin p → Bill (Fin r)) : InputFormula n p → Bill (InputFormula n r)
  | .atom a =>
    let t := i a
    ⟨.atom t.out,t.probes + 2⟩
  | .neg f =>
    let t := remap i f
    ⟨.neg t.out,t.probes + 2⟩
  | .disj f g =>
    let u := remap i f
    let v := remap i g
    ⟨.disj u.out v.out,u.probes + v.probes + 2⟩
  | .next C f =>
    let t := remap i f
    ⟨.next C t.out,t.probes + 2⟩
  | .always C f =>
    let t := remap i f
    ⟨.always C t.out,t.probes + 2⟩
  | .until C f g =>
    let u := remap i f
    let v := remap i g
    ⟨.until C u.out v.out,u.probes + v.probes + 2⟩

theorem remap_out (i : Fin p → Bill (Fin r)) (f : InputFormula n p) :
    (remap i f).out = rename (fun a => (i a).out) f := by
  induction f <;> simp only [remap,rename, *]

theorem remap_le (i : Fin p → Bill (Fin r)) (b : Nat)
    (h : ∀ a, (i a).probes ≤ b) (f : InputFormula n p) :
    (remap i f).probes ≤ f.decode.nodeCount * (b + 2) := by
  induction f with
  | atom a =>
    simp only [remap,InputFormula.decode,Formula.nodeCount,Nat.one_mul]
    exact Nat.add_le_add_right (h a) 2
  | neg g ih | next _ g ih | always _ g ih =>
    simp only [remap,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    omega
  | disj g t ih jh | «until» _ g t ih jh =>
    simp only [remap,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul]
    omega

theorem atoms_nil (f : InputFormula n p) : (atoms f []).out = ids f := by
  rw [atoms_out,List.append_nil]

def project (f : InputFormula n p) : Bill (InputFormula n (ids f).length) :=
  let t := atoms f []
  let u := remap (address f t.out (atoms_nil f)) f
  ⟨u.out,t.probes + u.probes⟩

theorem project_out (f : InputFormula n p) : (project f).out = projected f := by
  simp only [project,remap_out,address_out,projected]

theorem project_le (f : InputFormula n p) :
    (project f).probes ≤ f.decode.nodeCount * (3 * f.decode.nodeCount + 6) := by
  have b := remap_le _ _ (address_le f _ (atoms_nil f)) f
  have h := atoms_le f []
  simp only [project]
  rw [Nat.mul_add _ _ 6,Nat.mul_comm _ 6]
  rw [Nat.mul_add _ _ 2,Nat.mul_add _ _ 2,Nat.mul_comm _ 2] at b
  omega

/-- Count syntax nodes directly. One read per constructor and one
addition for each child, without constructing a decoded formula. -/
def nodes : InputFormula n p → Bill Nat
  | .atom _ => ⟨1,1⟩
  | .neg f | .next _ f | .always _ f =>
    let t := nodes f
    ⟨t.out + 1,t.probes + 2⟩
  | .disj f g | .until _ f g =>
    let u := nodes f
    let v := nodes g
    ⟨u.out + v.out + 1,u.probes + v.probes + 3⟩

theorem nodes_out (f : InputFormula n p) :
    (nodes f).out = f.decode.nodeCount := by
  induction f <;> simp only [nodes,InputFormula.decode,Formula.nodeCount, *]

theorem nodes_count (f : InputFormula n p) :
    (nodes f).probes + 1 = 2 * f.decode.nodeCount := by
  induction f <;> simp only [nodes,InputFormula.decode,Formula.nodeCount] <;> omega

structure Info (n r : Nat) where
  formula : InputFormula n r
  width : Nat
  nodes : Nat

/-- The scan and the calls to `address` both use the same list. -/
def prepare (f : InputFormula n p) : Bill (Info n (ids f).length) :=
  let t := atoms f []
  let u := remap (address f t.out (atoms_nil f)) f
  let v := Generate.count t.out
  let w := nodes f
  ⟨⟨u.out,v.out,w.out⟩,t.probes + u.probes + v.probes + w.probes + 1⟩

theorem prepare_out (f : InputFormula n p) :
    (prepare f).out = ⟨projected f,(ids f).length,f.decode.nodeCount⟩ := by
  simp only [prepare,remap_out,address_out,projected,(Generate.count_spec ..).1,atoms_nil,nodes_out]

theorem prepare_le (f : InputFormula n p) :
    (prepare f).probes ≤ f.decode.nodeCount * (3 * f.decode.nodeCount + 11) + 2 := by
  have b := project_le f
  have c := nodes_count f
  have h := ids_bound f
  change (project f).probes + (Generate.count (atoms f []).out).probes + (nodes f).probes + 1 ≤ _
  rw [(Generate.count_spec ..).2,atoms_nil,Nat.mul_add _ _ 11,Nat.mul_comm _ 11]
  rw [Nat.mul_add _ _ 6,Nat.mul_comm _ 6] at b
  omega

/-- Prepend the two signed pointers to the original subtree. At each
node read its tag, allocate two pairs and two cons cells. -/
def signInto : InputFormula n p → List (Code n p) → Bill (List (Code n p))
  | f@(.atom _), ys => ⟨(false,f) :: (true,f) :: ys,5⟩
  | f@(.neg g), ys | f@(.next _ g), ys | f@(.always _ g), ys =>
    let t := signInto g ys
    ⟨(false,f) :: (true,f) :: t.out,t.probes + 5⟩
  | f@(.disj g h), ys | f@(.until _ g h), ys =>
    let t := signInto h ys
    let u := signInto g t.out
    ⟨(false,f) :: (true,f) :: u.out,u.probes + t.probes + 5⟩

theorem signInto_out (f : InputFormula n p) (ys : List (Code n p)) :
    (signInto f ys).out = signed f ++ ys := by
  unfold signed
  induction f generalizing ys <;> rw [signInto,subs] <;>
    simp [List.flatMap_append,List.append_assoc, *]

theorem signInto_count (f : InputFormula n p) (ys : List (Code n p)) :
    (signInto f ys).probes = 5 * f.decode.nodeCount := by
  induction f generalizing ys <;>
    simp only [signInto,InputFormula.decode,Formula.nodeCount,Nat.mul_add,Nat.mul_one, *]

def sign (f : InputFormula n p) := signInto f []

theorem sign_out (f : InputFormula n p) : (sign f).out = signed f := by
  rw [sign,signInto_out,List.append_nil]

theorem sign_count (f : InputFormula n p) :
    (sign f).probes = 5 * f.decode.nodeCount := signInto_count _ _

end ATL.TreeAutomaton.Eval.Prepare
