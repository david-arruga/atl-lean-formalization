import ATL.Complexity.SATMatrixLoop

/-! Enter the paired controller from ordinary input symbols. BuildTypes
uses its own symbol permutation. Undo it inside the lifted transition. -/
namespace ATL.Complexity.SATMatrixInput
open Encoding SATCanvas SATChildView SATPairLayout DecisionLink

def builder := SATMatrixTape.work SATPairInput.builder
abbrev Cell := Symbol SATMatrixTape.width
def raw (b : Bool) : Cell := SATMatrixTape.whole.put (SATMatrixTape.half.put (SATPairInput.raw b) .blank) .blank

def wire (z : Cell) : Cell :=
  if z = .input false then raw false else if z = .input true then raw true
  else if z = raw false then .input false else if z = raw true then .input true else z

theorem inverse (z : Cell) : wire (wire z) = z := by
  by_cases a : z = .input false
  · subst z; rfl
  by_cases b : z = .input true
  · subst z; rfl
  by_cases c : z = raw false
  · subst z; rfl
  by_cases d : z = raw true
  · subst z; rfl
  simp [wire,a,b,c,d]

def start (w : Word) := SATMatrixTape.board SATMatrixLayout.zero (SATPairInput.start w)

theorem input (w : Word) : image wire (start w) = Machine.initialTape w := by
  funext i
  simp only [image,start,SATMatrixTape.board,SATMatrixLayout.zero,SATMatrixTape.pad,
    SATMatrixTape.save,SATPairInput.start,outer,pairTape,TrackProduct.joinTape,empty,
    SATCounterLayout.physical,Machine.initialTape]
  split
  · rfl
  cases w[i.toNat]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem build (w : Word) :
    ∃ t ≤ 2^(11*w.length+36), ∃ i v,
      Call builder 0 (start w) t (SATInput.parse w).isSome i v ∧
      ∀ x, SATInput.parse w = some x → i = -3 ∧ v = SATMatrixLoop.ready x (SATTypeLoop.flags x) := by
  obtain ⟨t,le,i,v,path,post⟩ := SATPairInput.build w
  refine ⟨t,le,i,_,SATMatrixTape.working SATMatrixLayout.zero path,?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  exact ⟨rfl,rfl⟩

end ATL.Complexity.SATMatrixInput
