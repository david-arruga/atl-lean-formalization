import ATL.Encoding.RelationChoiceWire
import ATL.Complexity.ClaimAccess

/-! Address a single successor by its local offset. No adjacency list
or label vector is needed to evaluate a field. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Vertex

namespace Rows
variable {S : Type} {A : S → Type} {size : S → Nat}
  (G : Arena S A) (codes : ∀ s, Numbering (A s) (size s))

structure Batch (α : Type) where
  count : Nat
  get : Fin count → α

def Batch.list {α : Type} (b : Batch α) := List.ofFn b.get

def prepend {α : Type} {m : Nat} (x : α) (f : Fin m → α) : Fin (m+1) → α
  | ⟨0,_⟩ => x
  | ⟨j+1,h⟩ => f ⟨j,Nat.lt_of_succ_lt_succ h⟩

@[simp] theorem prepend_zero {α : Type} {m : Nat} (x : α) (f : Fin m → α) :
    prepend x f 0 = x := rfl

@[simp] theorem prepend_succ {α : Type} {m : Nat} (x : α) (f : Fin m → α) (i : Fin m) :
    prepend x f i.succ = f i := rfl

def ports : Vertex A → Batch (Vertex A)
  | .base s b =>
    if G.all s then ⟨size s,fun j => pin s ((codes s).decode j) b⟩
    else
      let f := fun j => ask s (some ((codes s).decode j))
      if b then ⟨size s,f⟩ else ⟨size s + 1,prepend (ask s none) f⟩
  | .ask s c => ⟨size s,fun j =>
      let a := (codes s).decode j
      pin s a (flag G s c a)⟩
  | .pin s i b => ⟨1,fun _ => base (G.step s i) b⟩

theorem ports_eq (v : Vertex A) :
    (ports G codes v).list = neighbours G codes v := by
  cases v with
  | base s b =>
    cases b <;> cases h : G.all s <;>
      simp [ports,neighbours,offers,h] <;> simp [Batch.list,List.ofFn_succ]
  | ask => rfl
  | pin => rfl

variable {n a H : Nat} (M : Machine n a)
abbrev Point (n a H : Nat) := Vertex (Choice (n := n) (a := a) (H := H))

def request : Point n a H → Option Nat
  | .pin s _ _ => Stream.request s
  | _ => none

def localArena (w : Word) (v : Point n a H) :=
  arena M (Stream.localBoard M H ((request v).bind fun j => w[j]?))

theorem ports_local (w : Word) (v : Point n a H) :
    ports (localArena M w v) ClaimGame.choices v =
      ports (arena M (M.circle H w)) ClaimGame.choices v := by
  cases v with
  | base | ask => rfl
  | pin s i b =>
    change (⟨1,fun _ => base (ClaimGame.step M (Stream.localBoard M H
      (Stream.probe w s)) s i) b⟩ : Batch (Point n a H)) =
        ⟨1,fun _ => base (ClaimGame.step M (M.circle H w) s i) b⟩
    rw [Stream.step_probe]

end Rows

end ATL.Encoding.Listed.Relation.ChoiceGraph
