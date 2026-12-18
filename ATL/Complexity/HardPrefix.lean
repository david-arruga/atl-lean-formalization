import ATL.Complexity.HardWriter
import ATL.Complexity.ClaimStream

/-! Prefix emitters for the translated fragment. Correctness is stable
under any continuation word and any initial consumer state. -/
namespace ATL.Complexity.HardPrefix
open Encoding ClaimGame.Stream HardLogic
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)

def Writes (run : σ → σ) (f : F p) : Prop :=
  ∀ z tail, (putTree f.toInput tail).foldl emit z = tail.foldl emit (run z)

def tag (x y b : Bool) (z : σ) := emit (emit (emit z x) y) b
def sym (i : Fin p) (z : σ) := index emit i (tag emit false false false z)
def inv (u : σ → σ) (z : σ) := u (tag emit false false true z)
def alt (u v : σ → σ) (z : σ) := v (u (tag emit false true false z))
def step (u : σ → σ) (z : σ) := u (emit (tag emit false true true z) false)
def global (u : σ → σ) (z : σ) := u (emit (tag emit true false false z) false)

theorem symbol (i : Fin p) : Writes emit (sym emit i) (.atom i) := by
  intro z tail
  change (putIndex i tail).foldl emit (tag emit false false false z) = _
  rw [sym,index,emitIndex_eq,← List.foldl_append,← putIndex_append,List.nil_append]

variable {emit} {f g : F p} {u v : σ → σ}

theorem negative (h : Writes emit u f) : Writes emit (inv emit u) (.neg f) :=
  fun z tail => h (tag emit false false true z) tail

theorem choice (h : Writes emit u f) (k : Writes emit v g) :
    Writes emit (alt emit u v) (.disj f g) := by
  intro z tail
  exact (h (tag emit false true false z) (putTree g.toInput tail)).trans (k _ tail)

theorem nextAll (h : Writes emit u f) : Writes emit (step emit u) (ax f) :=
  fun z tail => h (emit (tag emit false true true z) false) tail

theorem alwaysAll (h : Writes emit u f) : Writes emit (global emit u) (ag f) :=
  fun z tail => h (emit (tag emit true false false z) false) tail

end ATL.Complexity.HardPrefix
