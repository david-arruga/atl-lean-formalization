import ATL.Complexity.IndexRun

/-! The two directions use the same endpoint banks in opposite roles.
The last edge occupies slot one so prepending recovers list order. -/
namespace ATL.Complexity.EndpointBanks
open IndexKernel WorklistMap
variable {n : Nat} (a : Input)

def swap : Input := ⟨a.values,a.keys⟩
def Holds : Edges n → Prop
  | [] => True
  | (u,v) :: xs => a.keys (xs.length+1) = u.val ∧ a.values (xs.length+1) = v.val ∧ Holds xs

def fromEdges (es : Edges n) : Input :=
  let v := es.reverse.toArray
  ⟨fun i => (v[i-1]?.map fun e => e.1.val).getD 0,
   fun i => (v[i-1]?.map fun e => e.2.val).getD 0⟩

theorem suffix (es ys : Edges n) : Holds (fromEdges (ys ++ es)) es := by
  induction es generalizing ys with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [Holds,show ys ++ (u,v) :: es = (ys ++ [(u,v)]) ++ es by simp]
    refine ⟨?_,?_,ih _⟩ <;> simp [fromEdges,List.reverse_append]

theorem canonical (es : Edges n) : Holds (fromEdges es) es :=
  suffix es []

end ATL.Complexity.EndpointBanks
