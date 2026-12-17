import ATL.Complexity.SATPairFragment

/-! A retained next word is either a source X or a continuation
generated at G or U. Both have coalition bits at the same offset. -/
namespace ATL.Complexity.SATSlotSite
open Encoding SATReadRows SATVirtual SATIntervals SATSite SATVoteSlots

def kind (g : Bool) : Kind := if g then .step else .plain
def word (x : FormulaInput) (i : Nat) (g : Bool) := key x ⟨i,kind g⟩
def active (x : FormulaInput) (i : Nat) (g : Bool) :=
  rowAt (output x) i (kind g) && (g || (source x i).take 3 == nextTag)
def operand (x : FormulaInput) (i : Nat) (g : Bool) := if g then i else i+(3+x.players)

variable (x : FormulaInput) (i : Nat) (g : Bool)

theorem marked (h : i ∈ SATIndex.positions x) : Mark x i :=
  (SATMarks.marked_iff x i).mpr ⟨i,h,rfl⟩

theorem retained (k : Kind) :
    rowAt (output x) i k = true ↔ ⟨i,k⟩ ∈ SATRetain.representatives x := by
  rw [← SATReadRows.ordered,recover,List.mem_flatMap]
  constructor
  · intro h
    have m : i ∈ SATIndex.positions x := by
      rw [bit] at h; split at h <;> simp_all
    obtain ⟨_,_⟩ := SATLocate.bounds x i (marked x i m)
    refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨k,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨by cases k <;> simp [variants],h⟩
  · rintro ⟨j,_,h⟩
    obtain ⟨l,hl,e⟩ := List.mem_map.mp h
    cases e
    exact (List.mem_filter.mp hl).2

theorem legal (h : active x i g = true) :
    i ∈ SATIndex.positions x ∧ kind g ∈ kinds (source x i) :=
  SATVirtual.member ((SATRetain.stable x _).subset
    ((retained x i _).mp (Bool.and_eq_true_iff.mp h).1))

theorem tag (h : active x i g = true) : (word x i g).take 3 = nextTag := by
  cases g
  · simpa [active,word,key,kind,render] using (Bool.and_eq_true_iff.mp h).2
  · rfl

theorem site (h : active x i g = true) :
    ∃ c : Vector Bool x.players, ∃ f : InputFormula x.players x.atoms,
      word x i g = payload (.next c f) ∧ mask x.players (source x i) = c.toList ∧
      At x (operand x i g) f ∧ Gap x i (i+(3+x.players)) := by
  obtain ⟨m,l⟩ := legal x i g h
  obtain ⟨a,u⟩ := atMark (marked x i m)
  rw [u.word] at l
  have b := tag x i g h
  unfold word at *
  simp only [key,u.word] at b ⊢
  cases g with
  | false =>
    cases a <;> simp [kind,render,payload,putTree,nextTag] at b
    case next c f =>
      obtain ⟨gap,t⟩ := nextChild u
      exact ⟨c,f,rfl,by simp [mask,payload,putTree],t,gap⟩
  | true =>
    have gap := temporal u l (.inl rfl)
    cases a <;> simp [kind,kinds,payload,putTree] at l
    case always c a => exact ⟨c,_,by simp [kind,render,nextTag,mask,payload,putTree],by simp [mask,payload,putTree],u,gap⟩
    case «until» c a b => exact ⟨c,_,by simp [kind,render,nextTag,mask,payload,putTree],by simp [mask,payload,putTree],u,gap⟩

end ATL.Complexity.SATSlotSite
