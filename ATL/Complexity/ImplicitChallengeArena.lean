import ATL.Complexity.ImplicitChallengeTable

/-! Two states per round and two terminals. A negative challenge takes one deterministic step to the corresponding root. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def row (h : p+p ≤ m) (f : CNF.Form m) (t : Node p) : Guarded.Row (m+1) 3 (p+p+2) :=
  if e : t.val < p then ⟨#v[false,false,true],menus m p,program h f ⟨t.val,e⟩⟩
  else if g : t.val < p+p then ⟨#v[false,true,false],menus m p,⟨[],root ⟨t.val-p,by omega⟩⟩⟩
  else ⟨#v[t.val == p+p,false,false],menus m p,⟨[],t⟩⟩

def arena (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) : Guarded.Input :=
  ⟨⟨m+1,by omega⟩,⟨3,by decide⟩,⟨p+p+2,by omega⟩,root ⟨p-1,by omega⟩,row h f⟩

theorem rootRow (h : p+p ≤ m) (f : CNF.Form m) (r : Fin p) :
    row h f (root r) = ⟨#v[false,false,true],menus m p,program h f r⟩ := by
  simp [row,root]

theorem negRow (h : p+p ≤ m) (f : CNF.Form m) (r : Fin p) :
    row h f (neg r) = ⟨#v[false,true,false],menus m p,⟨[],root r⟩⟩ := by
  simp [row,neg,Nat.not_lt.mpr (Nat.le_add_right p r.val)]

theorem yesRow (h : p+p ≤ m) (f : CNF.Form m) :
    row h f (yes p) = ⟨#v[true,false,false],menus m p,⟨[],yes p⟩⟩ := by
  simp [row,yes,show ¬ p+p < p by omega]

theorem noRow (h : p+p ≤ m) (f : CNF.Form m) :
    row h f (no p) = ⟨#v[false,false,false],menus m p,⟨[],no p⟩⟩ := by
  simp [row,no,show ¬ p+p+1 < p by omega,show ¬ p+p+1 < p+p by omega]

def mask (m l : Nat) := Vector.ofFn (Projection.first l (m+1))

def control (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat) (T : Node p → Prop) (t : Node p) :=
  (arena h f z).model.cpre (InputFormula.members (mask m l)) T t

theorem localStep (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat) (T : Node p → Prop)
    (t : Node p) [DecidablePred T] :
    control h f z l T t ↔ wins (row h f t) (Projection.first l (m+1)) (fun s => decide (T s)) := by
  have b : InputFormula.members (mask m l) = fun i => Projection.first l (m+1) i = true := by
    funext i
    simp [InputFormula.members,mask]
  have e : (fun s => decide (T s) = true) = T := by funext s; simp
  unfold control
  erw [b]
  have g := predecessor (arena h f z) t (Projection.first l (m+1)) (fun s : Node p => decide (T s))
  erw [e] at g
  exact g.symm

theorem positive (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat) (T : Node p → Prop)
    (r : Fin p) : control h f z l T (root r) ↔ force h l f r T := by
  classical
  rw [localStep,rootRow]
  simp only [wins,decide_eq_true_eq,force]

theorem negative (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat) (T : Node p → Prop)
    (r : Fin p) : control h f z l T (neg r) ↔ T (root r) := by
  classical
  rw [localStep,negRow]
  let j := move (m:=m) (fun _ => false) (Fin.last p)
  constructor
  · rintro ⟨x,g⟩
    exact of_decide_eq_true (g j)
  · exact fun g => ⟨j,fun _ => decide_eq_true g⟩

end ATL.Complexity.Implicit.Hard
