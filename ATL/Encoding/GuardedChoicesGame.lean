import ATL.Encoding.GuardedChoices
import ATL.Encoding.GuardedExpand
import ATL.Encoding.ListedSetSize

/-! Materialized ATS to implicit CGS conversion. The source supplies
indexed rows and per-player proposal lists. Copy references to the label
vectors, traverse each menu explicitly to obtain its length, and store
the lengths and the guarded program. No call to the original row is
needed to interpret the resulting list. -/
namespace ATL.Encoding.Guarded.FromATS
variable {k p q : Nat}

structure Entry (k p q : Nat) where
  labels : Vector Bool p
  counts : List Block.Positive
  length : counts.length = k
  program : Program k q

/-- Semantic readback. The menu entries come from the output. -/
def Entry.read (e : Entry k p q) : Row k p q where
  labels := e.labels
  menus i := e.counts[i.val]'(by rw [e.length]; exact i.isLt)
  program := e.program

/-- Each cons costs one inspection and one increment. -/
def count {X : Type} : List X → Bill Nat
  | [] => ⟨0,1⟩
  | _ :: xs =>
    let t := count xs
    ⟨t.out+1,t.cost+2⟩

theorem count_spec {X : Type} (xs : List X) :
    count xs = ⟨xs.length,2*xs.length+1⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count,ih]
    simp only [Bill.mk.injEq,List.length_cons,true_and]
    omega

variable (r : Listed.Row k p q)

/-- One indexed player access. Positivity proofs are erased. -/
def lengthOf (a : Fin k) : Bill Block.Positive :=
  let t := count (r.moves a)
  have e : t.out = (r.moves a).length := congrArg Bill.out (count_spec _)
  ⟨⟨t.out,e.symm ▸ r.positive a⟩,t.cost + 1⟩

theorem lengthOf_spec (a : Fin k) :
    (lengthOf r a).out = r.menus a ∧ (lengthOf r a).cost = 2*(r.menus a).val + 2 := by
  constructor
  · exact Subtype.ext (congrArg Bill.out (count_spec _))
  · simp only [lengthOf,count_spec]
    rfl

def counts := batch (lengthOf r)

theorem counts_out :
    (counts r).out = (List.finRange k).map r.menus := by
  simp only [counts,batch_out,(lengthOf_spec ..).1]

theorem counts_length : (counts r).out.length = k := by
  rw [counts_out,List.length_map,List.length_finRange]

theorem counts_cost :
    (counts r).cost = 2 * Listed.choices r.menus + 6*k + 2 := by
  have aux (as : List (Fin k)) :
      (as.map fun a => (lengthOf r a).cost).sum =
        2 * (as.map fun a => (r.menus a).val).sum + 2*as.length := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.sum_cons,ih,(lengthOf_spec ..).2,List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [counts,batch_cost,sum,aux,List.length_finRange]
  unfold Listed.choices
  omega

/-- The extra three units cover the source row access, a reference to
the labels and the entry constructor. -/
def package (s : Fin q) : Bill (Entry k p q) :=
  let cs := counts r
  let t := compile r s
  ⟨⟨r.labels,cs.out,counts_length r,t.out⟩,cs.cost + t.cost + 3⟩

theorem package_read (s : Fin q) : (package r s).out.read = row r s := by
  have e : (package r s).out.read.menus = r.menus := by
    funext a
    have h := batch_get (lengthOf r) a
    rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact a.isLt), (lengthOf_spec ..).1] at h
    exact Option.some.inj h
  exact congrArg (fun m => Row.mk r.labels m (compile r s).out) e

theorem package_size (s : Fin q) :
    ToExplicit.mass (package r s).out.read ≤ (package r s).cost := by
  rw [package_read]
  have h := compile_size r s
  simp only [ToExplicit.mass,row,package,counts_cost]
  omega

theorem package_cost (ok : r.Valid) (s : Fin q) :
    (package r s).cost ≤ 28*(q+1) * (r.weight+1) := by
  have h := r.choices_le ok
  have b := players_le r
  have a := compile_cost r ok s
  have u : r.weight+1 ≤ (q+1)*(r.weight+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  simp only [package,counts_cost]
  rw [Nat.mul_assoc 20] at a
  rw [Nat.mul_assoc 28]
  omega

variable (rs : Fin q → Listed.Row k p q)

def build := batch fun s => package (rs s) s

theorem build_length : (build rs).out.length = q := by
  rw [build,batch_out,List.length_map,List.length_finRange]

theorem build_get (s : Fin q) : (build rs).out[s.val]? = some (package (rs s) s).out :=
  batch_get _ _

/-- Interpret a completed table by its position, without consulting an
input ATS or converting its move lists a second time. -/
def readRows (es : List (Entry k p q)) (h : es.length = q) (s : Fin q) : Row k p q :=
  es[s.val]'(by rw [h]; exact s.isLt) |>.read

def output := readRows (build rs).out (build_length rs)

theorem output_eq (s : Fin q) : output rs s = row (rs s) s := by
  have h := build_get rs s
  rw [List.getElem?_eq_getElem (by rw [build_length]; exact s.isLt)] at h
  exact (congrArg Entry.read (Option.some.inj h)).trans (package_read _ _)

theorem output_expand (ok : ∀ s, (rs s).Valid) (s : Fin q) :
    (output rs s).expand = (rs s).compiled s := by
  rw [output_eq,expand_row _ (ok s)]

/-- Count states and each output row's program, players and menu sizes,
including unused alternatives. -/
def outputSize := q + sum fun s => ToExplicit.mass (output rs s)

theorem build_size : outputSize rs ≤ (build rs).cost := by
  have h : sum (fun s => ToExplicit.mass (output rs s)) ≤ sum (fun s => (package (rs s) s).cost) := by
    apply GameBounds.sum_mono
    intro s
    rw [output_eq,← package_read]
    exact package_size _ _
  rw [build,batch_cost,outputSize]
  omega

theorem build_cost (ok : ∀ s, (rs s).Valid) :
    (build rs).cost ≤ 28*(q+1) * (sum (fun s => (rs s).weight) + q) + 4*q + 2 := by
  rw [build,batch_cost,Nat.mul_add (28*(q+1))]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_affine
  intro s
  rw [← Nat.mul_succ]
  exact package_cost _ (ok s) s


theorem same_rows (hk : 0 < k) (ok : ∀ s, (rs s).Valid) :
    game hk (fun s => (output rs s).expand) = game hk (fun s => (rs s).compiled s) :=
  congrArg (game hk) (funext (output_expand rs ok))

variable (x : Listed.Source)

def compiledGame := game x.players.property fun s => (output x.rows s).expand

theorem same_model (ok : x.Valid) :
    (compiledGame x).toModel = (x.system ok).toModel := by
  rw [compiledGame,same_rows x.rows _ ok]
  rfl

theorem bisimulation (ok : x.Valid) :
    (x.system ok).toModel.AlternatingBisimulation (compiledGame x).toModel Eq := by
  rw [compiledGame,same_rows x.rows _ ok]
  exact x.covers ok

/-- Occurrence measure, also valid for repeated listings. -/
theorem occurrence_bound (ok : x.Valid) :
    (build x.rows).cost ≤ 64 * (x.states.val + x.memberships)^2 := by
  have b := build_cost x.rows ok
  change _ ≤ 28*(x.states.val+1)*(x.memberships+x.states.val) + 4*x.states.val + 2 at b
  rw [Nat.add_comm x.memberships,Nat.mul_assoc 28] at b
  have h := x.states.property
  have l : x.states.val + 1 ≤ 2*(x.states.val+x.memberships) := by omega
  have e := Nat.mul_le_mul_right (x.states.val+x.memberships) l
  rw [Nat.mul_assoc 2] at e
  have z : x.states.val+x.memberships ≤
      (x.states.val+x.memberships)*(x.states.val+x.memberships) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.pow_two]
  omega

/-- The reduced representation counts each set member exactly once.
No normalization step is hidden in this bound. -/
theorem quadratic (ok : x.Valid) (h : Listed.Sets.Reduced x) :
    outputSize x.rows ≤ (build x.rows).cost ∧
    (build x.rows).cost ≤ 64 * (Listed.Sets.size x)^2 := by
  rw [Listed.Sets.size,Listed.Sets.count_eq x h]
  exact ⟨build_size x.rows,occurrence_bound x ok⟩

end ATL.Encoding.Guarded.FromATS
