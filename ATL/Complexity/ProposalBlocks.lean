import ATL.Complexity.ProposalFiber

/-! Dense intervals for dependent rows. Encoding uses a prefix offset.
The inverse is a specification and need not be run during edge emission. -/
namespace ATL.Complexity.ProposalBlocks

variable {q : Nat}
abbrev Width (q : Nat) := Fin q → Nat
abbrev Slot (w : Width q) := (s : Fin q) × Fin (w s)
abbrev tail (w : Width (q+1)) : Width q := fun i => w i.succ

def total : {q : Nat} → Width q → Nat
  | 0, _ => 0
  | _+1, w => w 0 + total (tail w)

def offset : {q : Nat} → Width q → Fin q → Nat
  | 0, _, s => Fin.elim0 s
  | _+1, w, s => Fin.cases 0 (fun j => w 0 + offset (tail w) j) s

theorem sum (w : Width q) : total w = ((List.finRange q).map w).sum := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [total,ih,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    rfl

theorem bound (w : Width q) (s : Fin q) : offset w s + w s ≤ total w := by
  induction q with
  | zero => exact Fin.elim0 s
  | succ q ih =>
    cases s using Fin.cases with
    | zero => simp [offset,total]
    | succ i =>
      simp only [offset,Fin.cases_succ,total,Nat.add_assoc]
      exact Nat.add_le_add_left (ih (tail w) i) _

def pack (w : Width q) (s : Fin q) (i : Fin (w s)) : Fin (total w) :=
  ⟨offset w s+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (bound w s)⟩

def locate : {q : Nat} → (w : Width q) → Fin (total w) → Slot w
  | 0, _, j => Fin.elim0 j
  | _+1, w, j => Fin.addCases (motive := fun _ => Slot w)
      (fun i : Fin (w 0) => ⟨0,i⟩)
      (fun i : Fin (total (tail w)) =>
        let y := locate (tail w) i
        ⟨y.1.succ,y.2⟩) j

theorem get (w : Width q) (s : Fin q) (i : Fin (w s)) : locate w (pack w s i) = ⟨s,i⟩ := by
  induction q with
  | zero => exact Fin.elim0 s
  | succ q ih =>
    cases s using Fin.cases with
    | zero =>
      rw [locate,show pack w 0 i = Fin.castAdd (total (tail w)) i by
        apply Fin.ext; simp [pack,offset],Fin.addCases_left]
    | succ s =>
      rw [locate,show pack w s.succ i = Fin.natAdd (w 0) (pack (tail w) s i) by
        apply Fin.ext; simp [pack,offset,Nat.add_assoc],Fin.addCases_right,ih (tail w) s i]

theorem put (w : Width q) (i : Fin (total w)) :
    pack w (locate w i).1 (locate w i).2 = i := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.addCases (m := w 0) (n := total (tail w)) with
    | left j =>
      have e : Fin.castAdd (total (tail w)) j = pack w 0 j := by
        apply Fin.ext; simp [pack,offset]
      rw [e,get]
    | right j =>
      let y := locate (tail w) j
      have e : Fin.natAdd (w 0) j = pack w y.1.succ y.2 := by
        have h := congrArg Fin.val (ih (tail w) j)
        apply Fin.ext
        simpa [pack,offset,Nat.add_assoc,y] using congrArg (w 0 + ·) h.symm
      rw [e,get]

end ATL.Complexity.ProposalBlocks
