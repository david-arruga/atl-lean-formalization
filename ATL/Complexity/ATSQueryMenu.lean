import ATL.Complexity.ATSQuerySize

/-! Indexed writer for one player. Menus are sequential lists.
A zip supplies their local indices without repeated random access.
The positive clause and all negative clauses are built together
and the latter are attached directly to the given tail. -/
namespace ATL.Complexity.ATSQuery
open Encoding Encoding.Guarded ATSClauses.CNF

variable {k p q : Nat} (r : Listed.Row k p q) (c : Fin k → Bool) (a : Fin k)

def entries {α : Type} (xs : List α) : List (Fin xs.length × α) :=
  (List.finRange xs.length).zip xs

theorem entries_indices {α : Type} (xs : List α) :
    entries xs = (List.finRange xs.length).map fun i => (i,xs.get i) := by
  apply List.ext_getElem
  · simp [entries]
  · intro j h h'
    simp [entries]

theorem entries_values {α : Type} (xs : List α) : (entries xs).map Prod.snd = xs := by
  rw [entries_indices,List.map_map]
  apply List.ext_getElem
  · simp
  · intro j h h'
    rw [List.getElem_map,List.getElem_finRange]
    rfl

/-- Each incidence reads the mask and one destination, computes
one index, branches on the player bit and writes two signed
literals and a clause link. -/
def attach (v : Fin (variables r)) (tail : Form (variables r)) :
    List (Fin q) → Bill (Form (variables r))
  | [] => ⟨tail,1⟩
  | t :: ts =>
    let e := attach v tail ts
    let b := block r a t
    let l := if c a then v else b
    ⟨[(b,false),(l,false)] :: e.out,e.cost+16⟩

theorem attach_spec (i : Choice r a) (tail : Form (variables r)) (ts : List (Fin q)) :
    (attach r c a (pick r a i) tail ts).out = ts.map (incidence r c a i) ++ tail ∧
    (attach r c a (pick r a i) tail ts).cost = 16*ts.length+1 := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [attach,List.map_cons,List.cons_append,List.length_cons,ih.1,ih.2,
      incidence,true_and]
    omega

structure Bundle where
  positive : List (Lit r)
  negative : Form (variables r)
  cost : Nat

abbrev Item := Choice r a × List (Fin q)

variable (d : Nat) (hd : d = before r a.val)

/-- At each menu position, form its name from the current offset,
emit the selector and pay for a complete traversal of the proposal. -/
def gather (ticket : Choice r a → Fin (variables r)) (tail : Form (variables r)) : List (Item r a) → Bundle r
  | [] => ⟨[],tail,2⟩
  | (i,ts) :: xs =>
    let w := gather ticket tail xs
    let v := ticket i
    let f := attach r c a v w.negative ts
    ⟨(v,true) :: w.positive,f.out,w.cost+f.cost+11⟩

theorem gather_spec (tail : Form (variables r)) (xs : List (Item r a)) :
    let b := gather r c a (position r a d hd) tail xs
    b.positive = xs.map (fun v => (pick r a v.1,true)) ∧
    b.negative = (xs.flatMap fun v => v.2.map (incidence r c a v.1)) ++ tail ∧
    b.cost = 12*xs.length+16*Listed.mass (xs.map Prod.snd)+2 := by
  subst d
  dsimp only
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons item xs ih =>
    obtain ⟨i,ts⟩ := item
    obtain ⟨l,m,e⟩ := ih
    obtain ⟨w,z⟩ := attach_spec r c a i
      (gather r c a (position r a (before r a.val) rfl) tail xs).negative ts
    unfold pick at w z
    simp only [gather,w,z]
    simp only [l,m,e,List.map_cons,List.flatMap_cons,List.append_assoc,pick,
      List.length_cons,Listed.mass,List.sum_cons,true_and]
    omega

/-- The extra charge includes the menu read, length pass,
enumeration of positions, zip, offset update and outer links. -/
def push (tail : Bill (Form (variables r))) : Bill (Form (variables r)) :=
  let ys := r.moves a
  let b := gather r c a (position r a d hd) tail.out (entries ys)
  ⟨b.positive :: b.negative,tail.cost+b.cost+12*ys.length+14⟩

theorem push_spec (tail : Bill (Form (variables r))) :
    (push r c a d hd tail).out = player r c a ++ tail.out ∧
    (push r c a d hd tail).cost = tail.cost + 24*(r.menus a).val + 16*Listed.mass (r.moves a)+16 := by
  obtain ⟨l,m,e⟩ := gather_spec r c a d hd tail.out (entries (r.moves a))
  have len : (entries (r.moves a)).length = (r.moves a).length := by simp [entries]
  rw [entries_values,len] at e
  constructor
  · simp only [push,l,m]
    simp only [entries_indices,List.map_map,List.flatMap_map,Function.comp_def,
      player,chooseClause,List.cons_append]
  · simp only [push,e,Listed.Row.menus]
    omega

end ATL.Complexity.ATSQuery
