import ATL.Satisfiability.TreeEnvelope

/-! Eager equality comparisons for a direction probe. The same
successor may be represented in several ways, so comparison uses
mutual containment on both components. -/
namespace ATL.AlternatingTree
open Bill
variable {Q L : Type} {d : Nat} [DecidableEq Q]

namespace Bill

def findAll (xs : List Q) (q : Q) : Bill Bool :=
  let t := scan (probe fun x => x == q) xs
  ⟨t.out.any id,t.probes⟩

theorem find_out (xs : List Q) (q : Q) :
    (findAll xs q).out = xs.contains q := by
  apply Bool.eq_iff_iff.mpr
  simp [findAll,scan_out,probe]

theorem find_count (xs : List Q) (q : Q) :
    (findAll xs q).probes = xs.length := probe_count _ _

def included (xs ys : List Q) : Bill Bool :=
  let t := scan (findAll ys) xs
  ⟨t.out.all id,t.probes⟩

theorem included_out (xs ys : List Q) :
    (included xs ys).out = xs.all ys.contains := by
  simp only [included,scan_out,find_out,List.all_map,Function.comp_def,id]

theorem included_le (xs ys : List Q) :
    (included xs ys).probes ≤ xs.length * ys.length :=
  scan_le (findAll ys) xs _ (by intro x _; rw [find_count]; exact Nat.le_refl _)

def both (a b : Bill Bool) : Bill Bool := ⟨a.out && b.out,a.probes + b.probes⟩

def compareCell (c b : Cell Q) :=
  both (both (included c.onSet b.onSet) (included b.onSet c.onSet))
    (both (included c.waitSet b.waitSet) (included b.waitSet c.waitSet))

theorem compare_out (c b : Cell Q) :
    (compareCell c b).out = Data.same c b := by
  simp only [compareCell,both,included_out,Data.same]

theorem compare_le (c b : Cell Q) (h : Nat) (a : c.onSet.length ≤ h)
    (u : c.waitSet.length ≤ h) (g : b.onSet.length ≤ h) (v : b.waitSet.length ≤ h) :
    (compareCell c b).probes ≤ 4 * (h*h) := by
  have t := Nat.le_trans (included_le _ _) (Nat.mul_le_mul a g)
  have w := Nat.le_trans (included_le _ _) (Nat.mul_le_mul g a)
  have l := Nat.le_trans (included_le _ _) (Nat.mul_le_mul u v)
  have r := Nat.le_trans (included_le _ _) (Nat.mul_le_mul v u)
  simp only [compareCell,both]
  omega

end Bill

namespace Data
variable (D : Data L Q d)

def lookup (xs : List (Cell Q)) (c : Cell Q) : Bill Bool :=
  let t := scan (compareCell c) xs
  ⟨t.out.any id,t.probes⟩

theorem lookup_out (xs : List (Cell Q)) (c : Cell Q) :
    (lookup xs c).out = member xs c := by
  simp [lookup,member,scan_out,compare_out,List.any_map]

theorem lookup_le {xs : List (Cell Q)} (b : D.bounded xs) (c : Cell Q)
    (a : c.onSet.length ≤ D.states.length) (u : c.waitSet.length ≤ D.states.length) :
    (lookup xs c).probes ≤ 3 ^ D.states.length * (4 * (D.states.length*D.states.length)) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ b.1)
  exact scan_le (compareCell c) xs _ (fun y m =>
    compare_le c y _ a u (b.2 y m).1 (b.2 y m).2.1)

def hit (xs : List Q) (t : Table Q d) (i : Fin d) (y : Q) : Bill Bool :=
  let u := scan (fun q => findAll t (q,i,y)) xs
  ⟨u.out.any id,u.probes⟩

theorem hit_out (xs : List Q) (t : Table Q d) (i : Fin d) (y : Q) :
    (hit xs t i y).out = xs.any (fun q => t.contains (q,i,y)) := by
  simp only [hit,scan_out,find_out,List.any_map,Function.comp_def,id]
  apply Bool.eq_iff_iff.mpr
  simp

theorem hit_le (xs : List Q) (t : Table Q d) (i : Fin d) (y : Q) :
    (hit xs t i y).probes ≤ xs.length * t.length :=
  scan_le (fun q => findAll t (q,i,y)) xs t.length
    (by intro x _; rw [find_count]; exact Nat.le_refl _)

def sendBill (c : Cell Q) (t : Table Q d) (i : Fin d) : Bill (Cell Q) :=
  let track := if c.waitSet.isEmpty then c.onSet else c.waitSet
  let a := collect D.states (hit c.onSet t i)
  let b := collect D.states fun y =>
    let k := hit track t i y
    ⟨!D.good y && k.out,k.probes⟩
  ⟨⟨a.out,b.out⟩,a.probes + b.probes⟩

theorem send_out (c : Cell Q) (t : Table Q d) (i : Fin d) :
    (D.sendBill c t i).out = D.sendB c t i := by
  simp only [sendBill,sendB,collect_out,hit_out]

theorem send_le (c : Cell Q) (t : Table Q d) (i : Fin d)
    (a : c.onSet.length ≤ D.states.length) (u : c.waitSet.length ≤ D.states.length) :
    (D.sendBill c t i).probes ≤ 2 * (D.states.length * (D.states.length * t.length)) := by
  have b : (if c.waitSet.isEmpty then c.onSet else c.waitSet).length ≤ D.states.length :=
    by split <;> assumption
  rw [Nat.two_mul]
  unfold sendBill
  dsimp only
  apply Nat.add_le_add
  · apply collect_le
    exact fun y _ => Nat.le_trans (hit_le _ _ _ y) (Nat.mul_le_mul_right _ a)
  · apply collect_le
    exact fun y _ => Nat.le_trans (hit_le _ _ _ y) (Nat.mul_le_mul_right _ b)

def direction (xs : List (Cell Q)) (c : Cell Q) (t : Table Q d) (i : Fin d) :=
  (D.sendBill c t i).bind (lookup xs)

def directionCost (h d : Nat) :=
  2 * (h * (h * (h * (d*h)))) + 3 ^ h * (4 * (h*h))

theorem direction_spec {xs : List (Cell Q)} (b : D.bounded xs) {c : Cell Q}
    (m : c ∈ D.domain) {t : Table Q d} {a : L} (j : (a,t) ∈ choices D.states D.alphabet d)
    (i : Fin d) :
    (D.direction xs c t i).out = member xs (D.sendB c t i) ∧
    (D.direction xs c t i).probes ≤ directionCost D.states.length d := by
  simp only [direction,Bill.bind,send_out,lookup_out,true_and,directionCost]
  have z := D.domain_bound.2 _ m
  have w := D.send_size c t i
  exact Nat.add_le_add (Nat.le_trans (D.send_le c t i z.1 z.2.1)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (relation_size j)))))
    (D.lookup_le b _ w.1 w.2)

end Data
end ATL.AlternatingTree
