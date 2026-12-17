import ATL.Complexity.SATClosure

/-! Read the marked tape as a list of encoded closure entries. This is
a functional specification of the next phase, without a tape clock. -/
namespace ATL.Complexity.SATReadback
open Encoding DecisionLink SATIndex SATClosure SATIntervals TypeElimination

def addresses (s : Tape 21) (n : Nat) :=
  (List.range n).filter fun i : Nat => (BitTrack.read (s i)).1

def bits (s : Tape 21) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => (BitTrack.read (s i.val)).2 == .input true

private theorem ordered_unique {xs ys : List Nat} (a : xs.Pairwise (· < ·))
    (b : ys.Pairwise (· < ·)) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys => have := same j; simp at this
  | cons i xs ih =>
    cases ys with
    | nil => have := same i; simp at this
    | cons j ys =>
      obtain ⟨left,sa⟩ := List.pairwise_cons.mp a
      obtain ⟨right,sb⟩ := List.pairwise_cons.mp b
      have e : i = j := by
        have u := List.mem_cons.mp ((same i).mp (by simp))
        have v := List.mem_cons.mp ((same j).mpr (by simp))
        rcases u with h | h
        · exact h
        rcases v with g | g
        · exact g.symm
        exact False.elim (Nat.lt_asymm (right _ h) (left _ g))
      subst j
      refine congrArg (List.cons i) (ih sa sb ?_)
      intro j
      by_cases eq : j = i
      · subst j
        exact ⟨fun h => False.elim (Nat.lt_irrefl _ (left _ h)),
          fun h => False.elim (Nat.lt_irrefl _ (right _ h))⟩
      simpa [eq] using same j

theorem marks (x : FormulaInput) :
    addresses (result x) (encodeFormula x).length = positions x := by
  apply ordered_unique (List.pairwise_lt_range.filter _) (OpPositions.ordered ..).1
  intro i
  rw [List.mem_filter,List.mem_range,SATMarks.marked_iff]
  constructor
  · rintro ⟨_,j,h,e⟩
    rwa [show i = j by omega]
  · intro h
    exact ⟨(SATMarks.pending x).below i (List.mem_reverse.mpr h),i,h,rfl⟩

theorem original (x : FormulaInput) :
    bits (result x) (encodeFormula x).length = encodeFormula x := by
  apply List.ext_getElem (by simp [bits])
  intro i _ hi
  simp only [bits,List.getElem_ofFn]
  simp only [SATMarks.unchanged,Machine.initialTape_get _ _ hi]
  cases (encodeFormula x)[i] <;> rfl

def entries (s : Tape 21) (n : Nat) : List Word :=
  let w := bits s n
  match readHeader w with
  | none => []
  | some (k,r) =>
    match readHeader r with
    | none => []
    | some (p,_) => generate k p w (addresses s n)

theorem entries_eq (x : FormulaInput) :
    entries (result x) (encodeFormula x).length =
      generate x.players x.atoms (encodeFormula x) (positions x) := by
  simp only [entries,original,marks]
  simp only [encodeFormula,putFormula,readHeader_putHeader]

theorem prepared (w : Word) :
    ∃ t ≤ SATPrepare.budget w.length, SATPrepare.machine.FirstHalt w t
      (SATInput.parse w).isSome ∧ ∀ x, SATInput.parse w = some x →
      let c := SATPrepare.machine.run w t
      (entries c.tape c.head.toNat).eraseDups = (closure x.tree).map payload := by
  obtain ⟨t,le,halt,post⟩ := SATPrepare.complete w
  refine ⟨t,le,halt,?_⟩
  intro x hx
  obtain ⟨head,tape⟩ := post x hx
  dsimp only
  rw [head,tape,Int.toNat_natCast,((SATInput.parse_iff ..).mp hx).1,entries_eq,closure_eq]

private theorem emit_bound {k b : Nat} {w : Word} (hk : k ≤ b) (hw : w.length ≤ b) :
    (emit k w).length ≤ 4 ∧ (emit k w).flatten.length ≤ 4*(2*b+6) := by
  unfold emit
  split <;> simp [neg] <;> simp_all <;> omega

private theorem raw_bound (k p : Nat) (w : Word) (js : List Nat) (hk : k ≤ w.length) :
    (generate k p w js).length ≤ 4*js.length ∧
    (generate k p w js).flatten.length ≤ 4*js.length*(2*w.length+6) := by
  induction js with
  | nil => simp [generate]
  | cons i js ih =>
    have len : (slice k p w i).length ≤ w.length := by simp [slice]; omega
    obtain ⟨count,volume⟩ := emit_bound hk len
    rw [show generate k p w (i :: js) = emit k (slice k p w i) ++ generate k p w js by
      simp [generate],List.length_append,List.flatten_append,List.length_append,
      List.length_cons,Nat.mul_succ,Nat.add_mul (4*js.length)]
    omega

/-- Count all emitted words and their payload bits before deduplication.
This excludes separators and any work space of the implementing machine. -/
theorem volume (x : FormulaInput) :
    let b := (encodeFormula x).length
    let l := x.tree.decode.nodeCount
    let xs := entries (result x) b
    xs.length ≤ 4*l ∧ xs.flatten.length ≤ 4*l*(2*b+6) := by
  dsimp only
  rw [entries_eq]
  have e := SATMarks.size x
  rw [List.length_reverse] at e
  rw [← e]
  exact raw_bound _ _ _ _ (by rw [encodeFormula_length]; omega)

end ATL.Complexity.SATReadback
