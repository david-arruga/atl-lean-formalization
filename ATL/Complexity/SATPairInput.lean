import ATL.Complexity.SATPairLoop

/-! Enter the paired controller from ordinary input symbols. BuildTypes
uses its own symbol permutation. Undo it inside the lifted transition. -/
namespace ATL.Complexity.SATPairInput
open Encoding SATCanvas SATChildView SATPairLayout DecisionLink

def builder := TrackProduct.lift view (SATCounterLayout.convert SATBuildTypes.machine)
def raw (b : Bool) : Letter := view.put .blank (SATCounterLayout.raw b)

def wire (z : Letter) : Letter :=
  if z = .input false then raw false else if z = .input true then raw true
  else if z = raw false then .input false else if z = raw true then .input true else z

theorem inverse (z : Letter) : wire (wire z) = z := by
  by_cases a : z = .input false
  · subst z; rfl
  by_cases b : z = .input true
  · subst z; rfl
  by_cases c : z = raw false
  · subst z; rfl
  by_cases d : z = raw true
  · subst z; rfl
  simp [wire,a,b,c,d]

def start (w : Word) := outer (SATCounterLayout.physical (Machine.initialTape w))

theorem input (w : Word) : image wire (start w) = Machine.initialTape w := by
  funext i
  simp only [image,start,outer,pairTape,TrackProduct.joinTape,empty,
    SATCounterLayout.physical,Machine.initialTape]
  split
  · rfl
  cases w[i.toNat]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem output (x : FormulaInput) :
    outer (SATCounterLayout.physical (SATTypeRead.output x)) =
      SATPairLoop.ready x (SATTypeLoop.flags x) := by
  have inv (s : Tape space) : SATCounterLayout.physical (SATCounterLayout.physical s) = s := by
    funext j; exact SATCounterLayout.twice _
  rw [SATTypeRead.output,inv]
  rfl

theorem build (w : Word) :
    ∃ t ≤ 2^(11*w.length+36), ∃ i v,
      Call builder 0 (start w) t (SATInput.parse w).isSome i v ∧
      ∀ x, SATInput.parse w = some x → i = -3 ∧ v = SATPairLoop.ready x (SATTypeLoop.flags x) := by
  obtain ⟨t,le,i,v,path,post⟩ := SATBuildTypes.run w
  refine ⟨t,Nat.le_trans le (SATBuildTypes.bound _),i,_,
    TrackProduct.call view empty (SATCounterLayout.call path),?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  exact ⟨rfl,output x⟩

end ATL.Complexity.SATPairInput
