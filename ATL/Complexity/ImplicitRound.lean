import ATL.Complexity.ImplicitChoice

/-! Extract the history and both blocks and run the actual oracle verifier on the appropriate prefixes. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

open ATSOracleTape ATSOracleTape.Adaptive ATSVerifier ATSDialogue

variable {n a : Nat} (T : Table n a) (d k : Nat)

structure Round (d k : Nat) where
  word : Word
  answers : Fin ((word.length+2)^(d+1)) → Bool
  index : Fin ((word.length+2)^(d+1))
  x : Word
  y : Word
  left : x.length = (word.length+2)^k

namespace Round
variable {d k}
def history (u : Round d k) := ATSSequential.input u.word u.answers u.index []
def tape (u : Round d k) := ATSSequential.input u.word u.answers u.index (u.x ++ u.y)
def ctx (d k : Nat) := rawWords (tape (d:=d) (k:=k))

theorem ports : Emit (ctx d k) history ∧ Emit (ctx d k) x ∧ Emit (ctx d k) y := by
  have t : Emit (ctx d k) tape := ATSRetained.Family.input _ (some ())
  have v := t
  unfold tape ATSSequential.input at v
  simp only [prefix_pair] at v
  have l := (Header.read v).1
  have g := power (plus l (constant _ 2)) (d+1)
  have f : Num (ctx d k) (fun u => u.history.length) := by
    simp only [history,ATSSequential.input,List.length_append,prefix_length,List.length_ofFn,
      List.length_nil,Nat.add_zero]
    exact plus (plus (product (constant _ 2) l) (constant _ 1)) (plus g g)
  have e (u : Round d k) : u.tape = u.history ++ (u.x ++ u.y) := by
    simp [tape,history,ATSSequential.input]
  change Emit (ctx d k) (fun u => u.tape) at t
  simp only [e] at t
  obtain ⟨h,z⟩ := ATSCell.separate f t
  have b : Num (ctx d k) (fun u => u.x.length) := by
    simpa only [left] using power (plus l (constant _ 2)) k
  exact ⟨h,ATSCell.separate b z⟩

end Round

theorem payloadTest {X : Type} {C : Context X} {x y : X → Word} {V : Language}
    (p : InP V) (s j : Nat) (h : Emit C x) (g : Emit C y) :
    Emit C (fun u => proposed (x u)) ∧ Test C (fun u => payload V s j (x u) (y u)) := by
  obtain ⟨_,_,n,t⟩ := Count.read h
  have q := ATSCell.take n t
  have b := plus (size q) (constant _ 2)
  have r := ATSCell.cut n t
  have z := power b s
  have a := (Test.bit (lt (size r) z)).neg
  have u := invoke p (append (header q) (append (ATSCell.take z r) (ATSCell.take (power b j) g)))
  refine ⟨q,(a.both u).iff ?_⟩
  intro i
  simp [payload,proposed,suffixOf]

end ATL.Complexity.Implicit.Sequential
