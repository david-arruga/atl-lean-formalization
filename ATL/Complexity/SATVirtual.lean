import ATL.Complexity.SATClassify

/-! A closure entry is a source address and a choice of prefix. The
coalition of a generated continuation is read from the source word. -/
namespace ATL.Complexity.SATVirtual
open Encoding SATIntervals SATRepresentatives SATDistinct

inductive Kind where
  | plain | negative | step | negStep
  deriving DecidableEq, Repr

structure Entry where
  addr : Nat
  kind : Kind
  deriving DecidableEq, Repr

def notTag : Word := [false,false,true]
def nextTag : Word := [false,true,true]
def mask (k : Nat) (w : Word) := (w.drop 3).take k

def render (k : Nat) (w : Word) : Kind → Word
  | .plain => w
  | .negative => notTag ++ w
  | .step => nextTag ++ (mask k w ++ w)
  | .negStep => notTag ++ (nextTag ++ (mask k w ++ w))

def kinds : Word → List Kind
  | false :: false :: true :: _ => [.plain]
  | true :: false :: _ :: _ => [.plain,.negative,.step,.negStep]
  | _ => [.plain,.negative]

theorem emit (k : Nat) (w : Word) :
    (kinds w).map (render k w) = SATClosure.emit k w := by
  unfold kinds
  split <;> simp_all [SATClosure.emit,render,mask,nextTag,notTag,SATClosure.neg]

def source (x : FormulaInput) := slice x.players x.atoms (encodeFormula x)
def key (x : FormulaInput) (e : Entry) := render x.players (source x e.addr) e.kind
def groupAt (x : FormulaInput) (i : Nat) :=
  (kinds (source x i)).map (Entry.mk i)
def addresses (x : FormulaInput) := selected (output x) (encodeFormula x).length
def entries (x : FormulaInput) := (addresses x).flatMap (groupAt x)

theorem ordered (x : FormulaInput) :
    (entries x).map (key x) =
      SATClosure.generate x.players x.atoms (encodeFormula x) (addresses x) := by
  rw [entries,List.map_flatMap,SATClosure.generate,List.flatMap_map]
  simp only [groupAt,List.map_map,Function.comp_def,key]
  exact congrArg (fun f => (addresses x).flatMap f) (funext fun i => emit x.players (source x i))

theorem closure (x : FormulaInput) :
    ((entries x).map (key x)).eraseDups = (TypeElimination.closure x.tree).map payload := by
  rw [ordered,SATClosure.generate,addresses]
  have e := keys x
  dsimp only at e
  rw [e,expand_once]
  exact SATClosure.closure_eq x

theorem member {x : FormulaInput} {e : Entry} (h : e ∈ entries x) :
    e.addr ∈ SATIndex.positions x ∧ e.kind ∈ kinds (source x e.addr) := by
  obtain ⟨i,hi,g⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp g
  unfold addresses selected at hi
  rw [restore,SATReadback.marks] at hi
  exact ⟨(List.mem_filter.mp hi).1,hk⟩

theorem count (x : FormulaInput) :
    (entries x).length ≤ 4*x.tree.decode.nodeCount := by
  have cap (is : List Nat) : (is.flatMap (groupAt x)).length ≤ 4*is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have h : (groupAt x i).length ≤ 4 := by
        rw [groupAt,List.length_map]
        unfold kinds
        split <;> decide
      omega
  apply Nat.le_trans (cap _)
  apply Nat.mul_le_mul_left
  rw [addresses,selected,restore,SATReadback.marks,← SATMarks.size,List.length_reverse]
  exact List.length_filter_le ..

end ATL.Complexity.SATVirtual
