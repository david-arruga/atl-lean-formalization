import ATL.Complexity.SATQueryCell

/-! Composition for tests that restore the entire tape and cursor. -/
namespace ATL.Complexity.SATQueryLogic
open SATCanvas SATQueryTape DecisionLink DecisionSeq

def Tests (M : Proc) (i : Int) (s : Tape space) (b : Bool) (cap : Nat) :=
  ∃ t ≤ cap, Call M.2 i s t b i s

def seq (M N : Proc) : Proc := ⟨_,follow M.2 N.2⟩
def combine (f : Bool → Bool → Bool) (M N : Proc) : Proc :=
  ⟨_,BooleanLink.machine f M.2 N.2⟩
def const (b : Bool) : Proc := ⟨_,stop space b⟩
def invert (M : Proc) := combine (fun b _ => !b) M (const true)

variable {M N : Proc} {i : Int} {s : Tape space} {b c : Bool} {t u : Nat}

theorem Tests.raise (h : Tests M i s b t) (le : t ≤ u) : Tests M i s b u := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,Nat.le_trans ht le,p⟩

theorem Tests.seq (h : Tests M i s b t) (g : Tests N i s c u) :
    Tests (SATQueryLogic.seq M N) i s (b && c) (t+u) := by
  obtain ⟨_,ht,p⟩ := h
  cases b with
  | false => exact ⟨_,by omega,fail _ p⟩
  | true =>
    obtain ⟨_,hu,q⟩ := g
    exact ⟨_,Nat.add_le_add ht hu,pass p q⟩

theorem Tests.combine (f : Bool → Bool → Bool) (h : Tests M i s b t) (g : Tests N i s c u) :
    Tests (SATQueryLogic.combine f M N) i s (f b c) (t+u) := by
  obtain ⟨_,ht,p⟩ := h
  obtain ⟨_,hu,q⟩ := g
  exact ⟨_,Nat.add_le_add ht hu,BooleanLink.call f p q⟩

theorem constant (i : Int) (s : Tape space) (b : Bool) : Tests (const b) i s b 0 :=
  ⟨0,Nat.le_refl _,stopped _ _ b⟩

theorem Tests.invert (h : Tests M i s b t) : Tests (SATQueryLogic.invert M) i s (!b) t :=
  h.combine (fun b _ => !b) (constant i s true)

end ATL.Complexity.SATQueryLogic
