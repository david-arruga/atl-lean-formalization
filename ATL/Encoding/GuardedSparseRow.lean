import ATL.Encoding.GuardedSparse

/-! Materialized dense menus from arbitrarily named lists. Every list
is traversed to write its length, even when no guard reads that player.
Each equality test performs and pays for a fresh lookup. -/
namespace ATL.Encoding.Guarded.Sparse
open Compression
variable {k p q : Nat} (r : Named k p q)

/-- Tighten the size estimate independently of the lookup work. -/
theorem rewrite_size (g : Guard k) :
    (rewriteGuard (substitute r) g).out.size ≤ 2*g.size := by
  induction g with
  | atom a v => exact substitute_size r a v
  | _ => simp only [rewriteGuard,Guard.size] <;> omega

theorem rules_size (xs : Rules k q) :
    weight (rewriteRules (substitute r) xs).out ≤ 2*weight xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z xs ih =>
    obtain ⟨g,_⟩ := z
    have := rewrite_size r g
    simp only [rewriteRules,weight]
    omega

theorem program_size : (numbered r).program.size ≤ 4*formulaSize r.program := by
  have t := rules_size r r.program.rules
  have b := size_le r.program
  simp only [numbered,rewriteProgram,Program.size] at *
  omega

theorem players : k ≤ population r := by
  have h := GameBounds.sum_mono (List.finRange k) (fun _ => 1)
    (fun a => (r.moves a).names.length) (fun a => (r.moves a).positive)
  simpa only [population,sum,List.map_const',List.sum_replicate_nat,List.length_finRange,
    Nat.mul_one] using h

theorem numbered_size : ToExplicit.mass (numbered r) ≤ 4*rowSize r := by
  have h := players r
  have e : Listed.choices (numbered r).menus = population r := rfl
  have a := program_size r
  rw [ToExplicit.mass,e,rowSize]
  omega

def measure (a : Fin k) : Bill Block.Positive :=
  let t := FromATS.count (r.moves a).names
  have h : t.out = (r.moves a).names.length := congrArg Bill.out (FromATS.count_spec _)
  ⟨⟨t.out,h.symm ▸ (r.moves a).positive⟩,t.cost + 1⟩

theorem measure_out (a : Fin k) : (measure r a).out = dims r a :=
  Subtype.ext (congrArg Bill.out (FromATS.count_spec _))

theorem measure_cost (a : Fin k) : (measure r a).cost = 2*(r.moves a).names.length+2 := by
  simp only [measure,FromATS.count_spec]

def lengths := batch (measure r)

theorem lengths_length : (lengths r).out.length = k := by
  rw [lengths,batch_out,List.length_map,List.length_finRange]

theorem lengths_cost : (lengths r).cost ≤ 2*population r + 6*k+2 := by
  have h := sum_affine (fun a => (measure r a).cost) (fun a => (r.moves a).names.length)
    2 2 (fun a => Nat.le_of_eq (measure_cost r a))
  rw [lengths,batch_cost,population]
  omega

/-- Fetch a source row, retain its labels, and emit the new record. -/
def package : Bill (FromATS.Entry k p q) :=
  let d := lengths r
  let t := rewriteProgram (substitute r) r.program
  ⟨⟨r.labels,d.out,lengths_length r,t.out⟩,d.cost+t.cost+3⟩

theorem package_read : (package r).out.read = numbered r := by
  have e : (package r).out.read.menus = dims r := by
    funext a
    have h := batch_get (measure r) a
    rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact a.isLt),
      measure_out] at h
    exact Option.some.inj h
  exact congrArg (fun m => Row.mk r.labels m (numbered r).program) e

theorem package_cost (w : Nat) (hw : population r ≤ w) :
    (package r).cost ≤ (10*w+33)*rowSize r := by
  have u (a v) : (substitute r a v).cost ≤ 5*w+6 := by
    have := local_le (fun i => (r.moves i).names.length) a
    unfold population at hw
    exact Nat.le_trans (substitute_cost r a v) (by omega)
  have f := rewriteProgram_cost (substitute r) r.program _ u
  have g := Nat.mul_le_mul_left (5*w+6+8) (size_le r.program)
  rw [← Nat.mul_assoc (5*w+6+8) 2,show (5*w+6+8)*2 = 10*w+28 by omega] at g
  have l := lengths_cost r
  have h := players r
  have z : 1 ≤ formulaSize r.program := Nat.succ_pos _
  simp only [package,rowSize,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

end ATL.Encoding.Guarded.Sparse
