import ATL.Complexity.ATSFlagLiteral

/-! The traversal includes every state, including all eight patterns
for each clause. A repeated variable contributes one test per occurrence. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses ATSFlagScan

variable {X A : Type} {C : Context X} {m n : X → Nat}
  {g : (x : X) → Instance (m x) (n x)}

theorem allBits (xs : List A) {f : X → A → Bool} (a : ∀ i, Bit C (fun x => f x i)) :
    Bit C (fun x => xs.all (f x)) := by
  induction xs with
  | nil => exact letter C true
  | cons i xs ih => exact gate (· && ·) (a i) ih

theorem anyBit (xs : List A) {f : X → A → Bool} (a : ∀ i, Bit C (fun x => f x i)) :
    Bit C (fun x => xs.any (f x)) := by
  induction xs with
  | nil => exact letter C false
  | cons i xs ih => exact gate (· || ·) (a i) ih

theorem Available.label (a : Available C g) {j : (x : X) → Fin (n x)}
    (h : Num C (fun x => (j x).val)) (b : Pattern) :
    Bit C (fun x => ATSClauses.label (g x) (some (j x,b))) := by
  unfold ATSClauses.label
  apply anyBit
  intro i
  have p := component (a.atClause (j:=j) h) i
  have e : Bit C (fun x => ((g x).clause (j x) i).2) := atom_sign
    (n:=fun x => ((g x).clause (j x) i).1.val) p
  exact gate (· == ·) (letter C (b i)) e

theorem Available.test (a : Available C g) {j : (x : X) → Fin (n x)}
    (h : Num C (fun x => (j x).val)) {k : (x : X) → Fin (m x)}
    (p : Num C (fun x => (k x).val)) (b : Pattern) (v : Bool) :
    Bit C (fun x => bit (g x) (some (k x)) v (some (j x,b))) := by
  change Bit C (fun x => (List.finRange 3).all fun i =>
    ((g x).clause (j x) i).1 != k x || b i == v)
  apply allBits
  intro i
  have d := component (a.atClause (j:=j) h) i
  have e : Num C (fun x => ((g x).clause (j x) i).1.val) :=
    atom_index (b:=fun x => ((g x).clause (j x) i).2) d
  have u := gate (fun z w => !z || w) (equal e p) (letter C (b i == v))
  have eq {r : Nat} (i j : Fin r) : (i.val == j.val) = (i == j) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  simpa only [bne,eq] using u

theorem statesPass (h : Num C n) {f : (x : X) → State (n x) → Word}
    (root : Emit C (fun x => f x none))
    (step : ∀ b, Emit (extend h) (fun t => f t.1 (some (t.2,b)))) :
    Emit C (fun x => (states (n x)).flatMap (f x)) := by
  simp only [states,List.flatMap_cons,List.flatMap_assoc,List.flatMap_map]
  apply append root
  exact enumerate h (f:=fun x j => patterns.flatMap (fun b => f x (some (j,b))))
    (static patterns (f:=fun (t : Item n) b => f t.1 (some (t.2,b))) step)

theorem choices (h : Num C n) {f : (x : X) → State (n x) → Bool}
    (root : Bit C (fun x => f x none))
    (step : ∀ b, Bit (extend h) (fun t => f t.1 (some (t.2,b)))) :
    Emit C (fun x => flags ((states (n x)).map (f x))) := by
  apply frame
  have eq (x : X) : (states (n x)).map (f x) =
      (states (n x)).flatMap (fun s => [f x s]) := by
    induction states (n x) with
    | nil => rfl
    | cons s xs ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
  simp only [eq]
  exact statesPass h (f:=fun x s => [f x s]) root step

end ATL.Complexity.ATSRetained.Family
