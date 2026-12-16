import ATL.Complexity.WordSolve

/-! Feed the two endpoint arrays from numeric output to the indexed
worklist. Boundedness proofs are erased. The runtime cutoff is the
original state count and the runtime graph size is the emitted limit. -/
namespace ATL.Complexity.WordRegion
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open IndexMemory IndexBuild PendingStack SharedGraph SparseArena EndpointBanks

def zero : Bank := fun _ => 0
def blank : Rows := ⟨zero,zero,zero,zero⟩
def store : Store := ⟨blank,blank⟩
def work : Work := ⟨zero,zero,zero⟩

def input (l : List Edge) : IndexKernel.Input :=
  let v := l.reverse.toArray
  ⟨fun i => (v[i-1]?.map Prod.fst).getD 0,
   fun i => (v[i-1]?.map Prod.snd).getD 0⟩

theorem suffix {n : Nat} (l : List Edge) (es : WorklistMap.Edges n) :
    Holds (input (l ++ es.map (fun e => (e.1.val,e.2.val)))) es := by
  induction es generalizing l with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [Holds,List.map_cons,← List.singleton_append,← List.append_assoc]
    refine ⟨?_,?_,ih _⟩ <;> simp [input,List.reverse_append]

theorem forget (n : Nat) (l : List Edge) (h : ∀ e ∈ l, e.1 < n ∧ e.2 < n) :
    (SparseGraph.bounded n l h).map (fun e => (e.1.val,e.2.val)) = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [SparseGraph.bounded,List.pmap_cons,List.map_cons]
    exact congrArg (e :: ·) (ih _)

theorem holds (n : Nat) (l : List Edge) (h : ∀ e ∈ l, e.1 < n ∧ e.2 < n) :
    Holds (input l) (SparseGraph.bounded n l h) := by
  have a := suffix [] (SparseGraph.bounded n l h)
  rwa [forget,List.nil_append] at a

variable (player : Bool) (T : Fin q → Bool) (z : Output)
def region : Vector Bool q :=
  let l := z.first ++ z.second
  let marks := WordSolve.run (n := z.limit) (SparseSolve.owner q player) (SparseSolve.target T)
    (input l) l.length store work
  Vector.ofFn fun i : Fin q => marks i.val == 1

theorem agree (h : Fits q z) : region player T z = solve player T z h := by
  let es := SparseGraph.bounded z.limit (z.first ++ z.second) h.endpoints
  have len : es.length = (z.first ++ z.second).length := by simp [es,SparseGraph.bounded]
  apply Vector.ext
  intro i hi
  simp only [region,solve,SparseSolve.region,Vector.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← len]
  exact WordSolve.marks es _ _ _ store work (holds _ _ _) ⟨i,Nat.lt_of_lt_of_le hi h.capacity⟩

end ATL.Complexity.WordRegion
