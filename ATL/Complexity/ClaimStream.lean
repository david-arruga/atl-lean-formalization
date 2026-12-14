import ATL.Complexity.OwnerOrder

/-! Emit the fixed-query instance into an arbitrary bit consumer. State
and move loops visit increasing indices without building profile lists. -/
namespace ATL.Complexity.ClaimGame
open Encoding Circular

namespace Stream
variable {σ : Type}

/-- An increasing index loop with a consumer state. -/
def visit (k : Nat) (f : σ → Fin k → σ) (z : σ) :=
  k.fold (fun i h s => f s ⟨i,h⟩) z

theorem visit_eq (k : Nat) (f : σ → Fin k → σ) (z : σ) :
    visit k f z = (List.finRange k).foldl f z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    unfold visit
    rw [Nat.fold_succ]
    exact congrArg (fun s => f s (Fin.last k)) (ih (fun s i => f s i.castSucc))

variable (emit : σ → Bool → σ)

def header : Nat → σ → σ
  | 0, z => emit z false
  | n+1, z => header n (emit z true)

theorem header_eq (n : Nat) (z : σ) :
    header emit n z = (putHeader n []).foldl emit z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [header,putHeader,List.foldl_cons,ih]

def index {q : Nat} (i : Fin q) (z : σ) := emitBits emit (indexWidth q) i.val z

variable {n a H : Nat} (M : Machine n a) (G : Board n a H)

def row (z : σ) (j : StateId n a H) : σ :=
  let s := (states n a H).decode j
  let z := emit z (decide (s = .win))
  let z := header emit (moves s 0) z
  let z := header emit (moves s 1) z
  visit (ownerCount s) (fun acc u => index emit (target M G s u) acc) z

theorem row_eq (z : σ) (j : StateId n a H) :
    row emit M G z j = ((input M G).rows j).bits.foldl emit z := by
  rw [row_fields]
  simp only [row,visit_eq,index,emitIndex_eq,header_eq,List.foldl_append,List.foldl_flatMap,
    List.foldl_cons,List.foldl_nil]

def payload : Word := putTree (InputFormula.encode query queryDecisions) []

def frame (rows : σ → StateId n a H → σ) (z : σ) : σ :=
  let z := header emit 2 z
  let z := header emit 1 z
  let z := header emit (stateCount n a H) z
  let z := index emit ((states n a H).encode .root) z
  let z := visit (stateCount n a H) rows z
  payload.foldl emit z

def write (z : σ) : σ := frame emit (row emit M G) z

theorem write_eq (z : σ) :
    write emit M G z = (encodeGame (input M G)).foldl emit z := by
  rw [encodeGame,Block.seq_bits]
  simp only [write,frame,visit_eq,index,emitIndex_eq,header_eq,List.foldl_append,List.foldl_flatMap]
  have e : row emit M G = fun z j => ((input M G).rows j).bits.foldl emit z :=
    funext fun z => funext (row_eq emit M G z)
  rw [e]
  rfl

end Stream
end ATL.Complexity.ClaimGame
