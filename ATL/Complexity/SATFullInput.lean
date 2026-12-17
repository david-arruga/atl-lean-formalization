import ATL.Complexity.SATFullLoop

/-! Enter the full controller directly from a binary word. The
initial blank workspace is exposed by a fixed symbol permutation. -/
namespace ATL.Complexity.SATFullInput
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATPairLayout (image)

def builder := SATFullView.lift (SATCounterLayout.convert SATBuildTypes.machine)
abbrev Letter := Symbol W
def raw (b : Bool) : Letter :=
  TrackProduct.pack (SATCounterLayout.raw b) (.blank : Symbol SATLayerTape.width)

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

def start (w : Word) := clean (SATCounterLayout.physical (Machine.initialTape w))

theorem input (w : Word) : image wire (start w) = Machine.initialTape w := by
  funext i
  simp only [image,start,SATLayerInterface.clean,SATLayerResult.sheet,TrackProduct.tape,
    SATCounterLayout.physical,Machine.initialTape]
  split
  · rfl
  cases w[i.toNat]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem output (x : FormulaInput) :
    clean (SATCounterLayout.physical (SATTypeRead.output x)) =
      SATFullLoop.ready x (SATTypeLoop.flags x) := by
  have inv (s : Tape space) : SATCounterLayout.physical (SATCounterLayout.physical s) = s := by
    funext j; exact SATCounterLayout.twice _
  rw [SATTypeRead.output,inv]
  rfl

theorem build (w : Word) :
    ∃ t ≤ 2^(11*w.length+36), ∃ i v,
      Call builder 0 (start w) t (SATInput.parse w).isSome i v ∧
      ∀ x, SATInput.parse w = some x → i = -3 ∧ v = SATFullLoop.ready x (SATTypeLoop.flags x) := by
  obtain ⟨t,le,i,v,path,post⟩ := SATBuildTypes.run w
  refine ⟨t,Nat.le_trans le (SATBuildTypes.bound _),i,_,
    SATFullView.call (SATCounterLayout.call path),?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  exact ⟨rfl,output x⟩

end ATL.Complexity.SATFullInput
