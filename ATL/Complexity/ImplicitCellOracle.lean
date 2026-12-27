import ATL.Complexity.ImplicitCellTask

/-! One fixed two-block oracle for all schedules of this rule. Only the canonical history packet is supplied. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSSequential (earlier present)

def packet (w : Word) (a : Fin (span w) → Bool) (r : Fin (span w)) :=
  ATSSequential.input w a r []

structure Call where
  word : Word
  answers : Fin (span word) → Bool
  index : Fin (span word)
  x : Word
  y : Word
  left : x.length = base (packet word answers index)
  right : y.length = base (packet word answers index)

namespace Call

def raw (c : Call) := packet c.word c.answers c.index
def tape (c : Call) := ATSVerifier.prefixOf c.raw ++ (c.x ++ c.y)
def prior (c : Call) := List.ofFn (earlier c.answers c.index)
def context := rawWords tape

theorem ports :
    Emit context word ∧ Num context (fun c => c.index.val) ∧ Emit context prior ∧
    Emit context x ∧ Emit context y := by
  have a : Emit context tape := ATSRetained.Family.input context (some ())
  unfold tape at a
  simp only [ATSVerifier.prefix_pair] at a
  obtain ⟨len,rest⟩ := Header.read a
  obtain ⟨g,b⟩ := separate len rest
  have l : Num context (fun c => c.x.length) := by
    simpa only [left,base,raw] using plus len (constant context 2)
  obtain ⟨u,v⟩ := separate l b
  unfold raw packet ATSSequential.input at g
  simp only [ATSVerifier.prefix_pair,List.append_nil] at g
  obtain ⟨n,t⟩ := Header.read g
  obtain ⟨w,d⟩ := separate n t
  have f := power (plus n (constant _ 2)) 4
  obtain ⟨m,h⟩ := separate (u:=fun c : Call => List.ofFn (present c.index))
    (by simpa only [List.length_ofFn,span,base] using f) d
  have z := (Count.read m).2.2.1
  simp only [ATSCell.firstZero,ATSOracleTape.first_absent] at z
  exact ⟨w,z,h,u,v⟩

end Call

def Implements (R : Rule) (O : Word → Bool) :=
  ∀ (w : Word) (a : Fin (span w) → Bool) (r : Fin (span w)),
    O (packet w a r) = true ↔ Both (base (packet w a r)) (fun x y =>
      R.task w (List.ofFn (earlier a r)) x y r.val)

theorem oracle (R : Rule) :
    ∃ O : Word → Bool, InSigma2P (fun u => O u = true) ∧ Implements R O := by
  classical
  obtain ⟨w,n,h,x,y⟩ := Call.ports
  have clock : Num Call.context Call.context.size :=
    ATSRetained.Family.size (ATSRetained.Family.input Call.context (some ()))
  obtain ⟨V,p,t⟩ := onWords Call.tape (R.taskTest clock w h x y n)
  let L := fun u => Both (base u) (fun a b => V (ATSVerifier.prefixOf u ++ (a ++ b)))
  refine ⟨fun u => decide (L u),⟨V,1,1,p,fun u => ?_⟩,?_⟩
  · simp only [decide_eq_true_eq,Nat.pow_one]
    rfl
  · intro w a r
    simp only [decide_eq_true_eq]
    exact exists_congr fun x => and_congr_right (fun l =>
      forall_congr' fun y => forall_congr' fun d => t ⟨w,a,r,x,y,l,d⟩)

end ATL.Complexity.Implicit.Cells
