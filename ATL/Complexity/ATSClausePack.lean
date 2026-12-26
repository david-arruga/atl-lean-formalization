import ATL.Complexity.ATSClauseParse

/-! MC-011. Materialize the renamed clauses before giving indexed
access to the ATS writer. No indexed read of the input list and no
comparison of whole variable names is a unit operation. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding Guarded

variable (db : List Word) (h : 0 < db.length)

/-- Zero is a total fallback on an unrelated dictionary. Every
call from the actual translator looks up an occurring name. -/
def position (a : Word) : Fin db.length :=
  let v := (seek a db).out
  if e : v < db.length then ⟨v,e⟩ else ⟨0,h⟩

theorem position_val (a : Word) (e : a ∈ db) :
    (position db h a).val = (seek a db).out := by
  simp only [position,dif_pos ((seek_hit a db).mpr e)]

theorem recover (a : Word) (e : a ∈ db) : db.get (position db h a) = a := by
  simp only [List.get_eq_getElem,position_val db h a e,seek_eq]
  exact List.getElem_idxOf _

def rename (c : Triple) : Clause db.length :=
  fun i => (position db h (c i).1,(c i).2)

/-- Carry the answer and charge out of the same search. -/
def locate (a : Lit) : Bill (Fin db.length × Bool) :=
  let r := seek a.1 db
  let i : Fin db.length := if e : r.out < db.length then ⟨r.out,e⟩ else ⟨0,h⟩
  ⟨(i,a.2),r.cost+5⟩

def fill (c : Triple) : Bill (Clause db.length) :=
  let u := locate db h (c 0)
  let v := locate db h (c 1)
  let w := locate db h (c 2)
  ⟨(fun i => if i.val = 0 then u.out else if i.val = 1 then v.out else w.out),
    u.cost+v.cost+w.cost+6⟩

theorem fill_eq (c : Triple) : (fill db h c).out = rename db h c := by
  funext i
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl | rfl | rfl <;> rfl

theorem fill_bound (c : Triple) : (fill db h c).cost ≤ 18*cells db+27 := by
  have a := seek_cost (c 0).1 db
  have b := seek_cost (c 1).1 db
  have d := seek_cost (c 2).1 db
  dsimp only [fill,locate]
  omega

def build : Form → Bill (List (Clause db.length))
  | [] => ⟨[],2⟩
  | c :: f =>
    let a := fill db h c
    let r := build f
    ⟨a.out :: r.out,a.cost+r.cost+4⟩

theorem build_eq (f : Form) : (build db h f).out = f.map (rename db h) := by
  induction f with
  | nil => rfl
  | cons c f ih => simp only [build,fill_eq,ih,List.map_cons]

theorem build_bound (f : Form) :
    (build db h f).cost ≤ f.length*(18*cells db+31)+2 := by
  induction f with
  | nil => simp [build]
  | cons c f ih =>
    have := fill_bound db h c
    rw [build,List.length_cons,Nat.succ_mul]
    dsimp only
    omega

variable (f : Form) (hf : 0 < f.length)

theorem names_positive (h : 0 < f.length) : 0 < (names f).length := by
  rw [names_length]
  omega

/-- Charge the dictionary scan, length counters and copying the
result to an array at 24 small operations per clause plus setup. -/
def pack : Bill (Instance (names f).length f.length) :=
  let d := names f
  let u := build d (names_positive f hf) f
  let a := u.out.toArray
  have l : a.size = f.length := by
    simp only [a,u,List.size_toArray,build_eq,List.length_map]
  ⟨⟨fun j => a[j.val]'(l.symm ▸ j.isLt),hf⟩,u.cost+24*f.length+8⟩

theorem pack_get (j : Fin f.length) :
    (pack f hf).out.clause j = rename (names f) (names_positive f hf) (f.get j) := by
  simp only [pack,List.getElem_toArray,build_eq,List.getElem_map,List.get_eq_getElem]

theorem pack_bound :
    (pack f hf).cost ≤ f.length*(18*cells (names f)+55)+10 := by
  have a := build_bound (names f) (names_positive f hf) f
  dsimp only [pack]
  rw [Nat.mul_add] at a ⊢
  omega

end ATL.Complexity.ATSClauses.Binary
