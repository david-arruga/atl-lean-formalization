import ATL.Complexity.SATPhysical

/-! Validate an arbitrary word, index original nodes and classify every
occurrence. A successful halt means well-formedness, independently of SAT. -/
namespace ATL.Complexity.SATDistinct
open Encoding SATFlags SATTracks SATPhysical DecisionLink DecisionSeq

abbrev prepare := TrackProduct.lift out (work
  (TrackProduct.lift (TrackProduct.plain 16 21) SATPrepare.machine))
abbrev machine := convert (follow prepare SATFlags.machine)

def budget (n : Nat) := SATPrepare.budget n + (n+1)*price n

def output (x : FormulaInput) :=
  physical (board (fill x blank (SATIndex.positions x).reverse) (SATIndex.result x))

theorem prepareCall (w : Word) :
    ∃ t ≤ SATPrepare.budget w.length, ∃ l v,
      Call prepare 0 (board blank (Machine.initialTape w)) t
        (SATInput.parse w).isSome l (board blank v) ∧
      ∀ x, SATInput.parse w = some x → l = w.length ∧ v = SATIndex.result x := by
  obtain ⟨t,le,l,v,path,post⟩ := SATPrepare.run w
  have a := TrackProduct.call (TrackProduct.plain 16 21) (SATPins.tags SATPins.empty) path
  have b := TrackProduct.call outer (SATPins.tags SATPins.empty) a
  exact ⟨t,le,l,v,TrackProduct.call out blank b,post⟩

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome l v ∧
      ∀ x, SATInput.parse w = some x → l = -3 ∧ v = output x := by
  obtain ⟨t,le,l,v,path,post⟩ := prepareCall w
  cases h : SATInput.parse w with
  | none =>
    rw [h] at path
    have p := SATPhysical.call (fail SATFlags.machine path)
    rw [initialTape] at p
    exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),_,_,p,by simp⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x h
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
    rw [h] at path
    obtain ⟨u,hu,rest⟩ := sweep x pos _ _ blank (Nat.le_refl _) (SATMarks.pending x)
    have len : (SATIndex.positions x).reverse.length ≤ (encodeFormula x).length := by
      rw [SATMarks.size,encodeFormula_length]
      have := nodes_le_payload x.tree (indexWidth x.atoms)
      omega
    have cap := Nat.le_trans hu (Nat.mul_le_mul_right _ (Nat.add_le_add_right len 1))
    have both := SATPhysical.call (pass path rest)
    rw [initialTape] at both
    exact ⟨_,Nat.add_le_add le cap,_,_,both,by simp [output]⟩

def flag (s : Tape space) (i : Nat) :=
  (TrackProduct.read 0 width (exchange (s i))).1

private theorem filled (x : FormulaInput) (js : List Nat) (a : Flags) (i : Nat) :
    fill x a js i = if i ∈ js then .input (SATFresh.fresh x i) else a i := by
  induction js generalizing a with
  | nil => simp [fill]
  | cons j js ih =>
    rw [fill,ih]
    simp only [stamp,List.mem_cons,Int.ofNat_inj]
    by_cases h : i = j
    · subst j; simp
    · simp [h]

theorem flags (x : FormulaInput) (i : Nat) :
    flag (output x) i = if i ∈ SATIndex.positions x then .input (SATFresh.fresh x i)
      else .blank := by
  simp only [flag,output,physical,twice,board,TrackProduct.tape,TrackProduct.unpack,
    filled,List.mem_reverse,blank]

theorem complete (w : Word) :
    ∃ t ≤ budget w.length, machine.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        let c := machine.run w t
        c.head = -3 ∧ c.tape = output x ∧ ∀ i : Nat,
          flag c.tape i = .input true ↔ i ∈ SATIndex.positions x ∧
            ∀ j ∈ SATIndex.positions x, j < i → SATTrial.item x i ≠ SATTrial.item x j := by
  obtain ⟨t,le,l,v,path,post⟩ := run w
  obtain ⟨halt,head,tape⟩ := initial path
  refine ⟨t,le,halt,?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  refine ⟨head,tape,?_⟩
  intro i
  rw [tape,flags]
  split <;> simp_all only [SATFresh.first_iff,Symbol.input.injEq,true_and,false_and,
    reduceCtorEq,iff_self]

end ATL.Complexity.SATDistinct
