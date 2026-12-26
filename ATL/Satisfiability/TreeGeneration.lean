import ATL.Satisfiability.TreeCharges

/-! Eager enumeration with persistent lists. Charge one unit for each
list case (including nil), cons, pair or new cell. Reusing an existing
suffix or a component by reference costs no copy. The counter and its
pair are instrumentation. The mapping fee covers building one payload. -/
namespace ATL.AlternatingTree.Generate
variable {X Y : Type}

def copy (ys : List X) : List X → Bill (List X)
  | [] => ⟨ys,1⟩
  | x :: xs =>
    let t := copy ys xs
    ⟨x :: t.out,t.probes + 2⟩

theorem copy_spec (ys xs : List X) :
    (copy ys xs).out = xs ++ ys ∧ (copy ys xs).probes = 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [copy]
  | cons x xs ih =>
    simp only [copy,ih.1,ih.2,List.cons_append,List.length_cons,true_and]
    omega

def transform (fee : Nat) (f : X → Y) : List X → Bill (List Y)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let t := transform fee f xs
    ⟨f x :: t.out,t.probes + (2 + fee)⟩

theorem transform_spec (fee : Nat) (f : X → Y) (xs : List X) :
    (transform fee f xs).out = xs.map f ∧
    (transform fee f xs).probes = xs.length * (2 + fee) + 1 := by
  induction xs with
  | nil => simp [transform]
  | cons x xs ih =>
    simp only [transform,ih.1,ih.2,List.map_cons,List.length_cons,Nat.succ_mul,true_and]
    omega

def selections : List X → Bill (List (List X))
  | [] => ⟨[[]],2⟩
  | x :: xs =>
    let t := selections xs
    let m := transform 1 (x :: ·) t.out
    let c := copy m.out t.out
    ⟨c.out,t.probes + m.probes + c.probes + 1⟩

theorem selections_spec (xs : List X) :
    (selections xs).out = subsets xs ∧
    (selections xs).probes + 3 = 5 * 2 ^ xs.length + 3 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have k := ih.2
    simp only [selections,ih.1,(copy_spec ..).1,(copy_spec ..).2,
      (transform_spec ..).1,(transform_spec ..).2,subsets_length,subsets,
      List.length_cons,Nat.pow_succ,true_and]
    omega

def product (ys : List Y) : List X → Bill (List (X × Y))
  | [] => ⟨[],1⟩
  | x :: xs =>
    let t := product ys xs
    let m := transform 1 (x, ·) ys
    let c := copy t.out m.out
    ⟨c.out,t.probes + m.probes + c.probes + 1⟩

theorem product_spec (ys : List Y) (xs : List X) :
    (product ys xs).out = cross xs ys ∧
    (product ys xs).probes = xs.length * (5 * ys.length + 3) + 1 := by
  induction xs with
  | nil => simp [product,cross]
  | cons x xs ih =>
    simp only [product,ih.1,ih.2,(copy_spec ..).1,(copy_spec ..).2,
      (transform_spec ..).1,(transform_spec ..).2,List.length_map,List.length_cons,Nat.succ_mul]
    exact ⟨rfl,by omega⟩

def tabulate {n : Nat} (f : Fin n → X) : Bill (List X) :=
  Fin.foldr n (fun i t => ⟨f i :: t.out,t.probes + 2⟩) ⟨[],1⟩

theorem tabulate_spec {n : Nat} (f : Fin n → X) :
    (tabulate f).out = List.ofFn f ∧ (tabulate f).probes = 2*n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have u := ih (fun i => f i.succ)
    unfold tabulate at *
    rw [Fin.foldr_succ,List.ofFn_succ]
    simp only [u.1,u.2,true_and]
    omega

def indices (n : Nat) := tabulate (id : Fin n → Fin n)

theorem indices_spec (n : Nat) :
    (indices n).out = List.finRange n ∧ (indices n).probes = 2*n+1 :=
  tabulate_spec _

def cells : List X → Bill (List (Cell X))
  | [] => ⟨[⟨[],[]⟩],3⟩
  | q :: qs =>
    let t := cells qs
    let a := transform 2 (Cell.add q) t.out
    let w := transform 3 (Cell.owe q) t.out
    let c := copy a.out t.out
    let e := copy w.out c.out
    ⟨e.out,t.probes + a.probes + w.probes + c.probes + e.probes + 1⟩

theorem cells_spec (qs : List X) :
    (cells qs).out = Cell.codes qs ∧
    2 * (cells qs).probes + 9 = 15 * 3 ^ qs.length + 10 * qs.length := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    have k := ih.2
    simp only [cells,ih.1,(copy_spec ..).1,(copy_spec ..).2,
      (transform_spec ..).1,(transform_spec ..).2,List.length_append,List.length_map,
      Cell.count,Cell.codes,List.length_cons,Nat.pow_succ,true_and]
    omega

end ATL.AlternatingTree.Generate
