import ATL.Complexity.ATSPrintIndexRuns

/-! Reject malformed counters and out-of-range values before pushing
any output. The same program handles empty input and a maximal value
whose stack is longer than the cardinality stack. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack

def Legal (s i : Word) : Prop :=
  s = unary s.length ∧ i = unary i.length ∧ i.length < s.length

def Rejected (x : S) (cost : Nat) (tail : Word) :=
  ∃ y : S, Route x cost y ∧ y.control = .done false ∧ y.stacks .output = tail

private theorem decline {x : S} {c : Nat} {tail : Word}
    (h : (program.tick x).control = .done false)
    (e : (program.tick x).stacks .output = tail)
    (l : 1 ≤ c) (live : program.answer x.control = none := by rfl) :
    Rejected x c tail :=
  ⟨_,(single (x := x) (y := program.tick x) rfl (fun _ => rfl) live).mono l,h,e⟩

private theorem preceded {x y : S} {a b c : Nat} {tail : Word} (p : Route x a y)
    (h : Rejected y b tail) (l : a+b ≤ c) : Rejected x c tail := by
  obtain ⟨v,u,g⟩ := h
  exact ⟨v,(p.trans u).mono l,g⟩

private theorem read_bad (s i : Word) (u v : Nat) (tail : Word) (bad : ¬Legal (true :: s) i) :
    Rejected (cfg .read s i 0 0 u v tail) (s.length+1) tail := by
  induction s generalizing i u v with
  | nil =>
    cases i with
    | nil => exact False.elim (bad ⟨rfl,rfl,by decide⟩)
    | cons b i => cases b <;> exact decline rfl rfl (by decide)
  | cons b s ih =>
    cases b with
    | false =>
      cases i with
      | nil => exact decline rfl rfl (by omega)
      | cons a i => cases a <;> exact decline rfl rfl (by omega)
    | true =>
      cases i with
      | nil =>
        have p : Route (cfg .read (true :: s) [] 0 0 u v tail) 1
            (cfg .read s [] 0 0 (u+1) v tail) :=
          single rfl (by intro j; cases j <;> rfl)
        apply preceded p (ih [] _ _ _) (by simp only [List.length_cons]; omega)
        rintro ⟨h,_,_⟩
        exact bad ⟨congrArg (true :: ·) h,rfl,by simp⟩
      | cons a i =>
        cases a with
        | false => exact decline rfl rfl (by omega)
        | true =>
          have p : Route (cfg .read (true :: s) (true :: i) 0 0 u v tail) 1
              (cfg .read s i 0 0 (u+1) (v+1) tail) :=
            single rfl (by intro j; cases j <;> rfl)
          apply preceded p (ih i _ _ _) (by simp only [List.length_cons]; omega)
          rintro ⟨h,g,j⟩
          exact bad ⟨congrArg (true :: ·) h,congrArg (true :: ·) g,Nat.succ_lt_succ j⟩

theorem reject (s i tail : Word) (h : ¬Legal s i) :
    Rejected (cfg .start s i 0 0 0 0 tail) (s.length+1) tail := by
  cases s with
  | nil => exact decline rfl rfl (by decide)
  | cons b s =>
    cases b with
    | false => exact decline rfl rfl (by omega)
    | true =>
      have p : Route (cfg .start (true :: s) i 0 0 0 0 tail) 1
          (cfg .read s i 0 0 0 0 tail) := single rfl (by intro j; cases j <;> rfl)
      exact preceded p (read_bad _ _ _ _ _ h) (by simp only [List.length_cons]; omega)

theorem legal (s i tail : Word) (h : Legal s i) :
    Route (cfg .start s i 0 0 0 0 tail) (14*s.length)
      (cfg (.done true) s i 0 0 0 0 (putIndex ⟨i.length,h.2.2⟩ tail)) := by
  have p := write (N := s.length) ⟨i.length,h.2.2⟩ tail
  dsimp only [ready] at p
  simpa only [←h.1,←h.2.1] using p

end ATL.Complexity.ATSPrintIndex
