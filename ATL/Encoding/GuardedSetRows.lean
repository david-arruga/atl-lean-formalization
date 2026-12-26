import ATL.Encoding.GuardedSetTrie

/-! Materialize a normalized menu for every player once before
generating guards. The order and all representatives agree with
Listed.Sets.clean, including for noncanonical input order. -/
namespace ATL.Encoding.Guarded.FromATS.Canonical
variable {k p q : Nat}

/-- Process the tail first to keep the last occurrence of each
support. Five units per menu cell reserve a list inspection, reading
the prior membership bit, branching, a possible cons and a pair. -/
def menu : List (List (Fin q)) → Bill (Trie × List (List (Fin q)))
  | [] => ⟨(.empty,[]),2⟩
  | x :: xs =>
    let tail := menu xs
    let u := inspect x
    let step := Trie.put u.out.1 tail.out.1
    ⟨(step.out.2,if step.out.1 then tail.out.2 else u.out.2 :: tail.out.2),
      tail.cost + u.cost + step.cost + 5⟩

theorem menu_has (xs : List (List (Fin q))) (y : List (Fin q)) :
    Trie.has (key y) (menu xs).out.1 = true ↔
      Listed.Sets.support y ∈ Listed.Sets.moves xs := by
  induction xs with
  | nil => simp [menu,Trie.absent,Listed.Sets.moves]
  | cons x xs ih =>
    simp only [menu,inspect_out,Trie.updated,key_eq,ih,Listed.Sets.occurs,
      List.map_cons,List.mem_cons]

theorem menu_out (xs : List (List (Fin q))) :
    (menu xs).out.2 = Listed.Sets.moves xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [menu,Listed.Sets.moves]
    simp only [inspect_out,Trie.previous,menu_has,ih]

theorem menu_cost (xs : List (List (Fin q))) :
    (menu xs).cost = q*(3*Listed.mass xs+19*xs.length)+14*xs.length+2 := by
  induction xs with
  | nil => simp [menu,Listed.mass]
  | cons x xs ih =>
    simp only [menu,inspect_out,Trie.put_cost,key,List.length_map,List.length_finRange,
      inspect_cost,ih,Listed.mass,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.mul_succ]
    omega

variable (r : Listed.Row k p q)

/-- Read the original indexed menu once. Each player starts with an
empty trie. Only the normalized lists survive to the next stage. -/
def collect (a : Fin k) : Bill (List (List (Fin q))) :=
  let v := menu (r.moves a)
  ⟨v.out.2,v.cost+1⟩

/-- Fill a reserved array of references in order. A nonempty
cell costs one inspection, one slot write and one index advance. -/
def store {α : Type} (a : Array α) : List α → Bill (Array α)
  | [] => ⟨a,1⟩
  | y :: ys =>
    let t := store (a.push y) ys
    ⟨t.out,t.cost+3⟩

theorem store_spec {α : Type} (a : Array α) (xs : List α) :
    (store a xs).out.toList = a.toList ++ xs ∧
    (store a xs).cost = 3*xs.length+1 := by
  induction xs generalizing a with
  | nil => simp [store]
  | cons y ys ih =>
    simp only [store,(ih _).1,(ih _).2,Array.toList_push,List.append_assoc,
      List.singleton_append,List.length_cons,true_and]
    omega

theorem store_out {α : Type} (n : Nat) (xs : List α) :
    (store (Array.mkEmpty n) xs).out = xs.toArray := by
  apply Array.toList_inj.mp
  rw [(store_spec ..).1,Array.mkEmpty_eq,List.toList_toArray]
  rfl

/-- Reserve exactly k slots. Charge for the allocation and packaging
in addition to both traversals. Later lookups use the same word tariff
as supplied indexed menus. -/
def index : Bill (Vector (List (List (Fin q))) k) :=
  let t := batch (collect r)
  let a := store (Array.mkEmpty k) t.out
  have h : a.out.size = k := by
    simp only [a,t,store_out,List.size_toArray,batch_out,List.length_map,List.length_finRange]
  ⟨⟨a.out,h⟩,t.cost + a.cost + 2⟩

theorem index_read (a : Fin k) :
    (index r).out[a.val] = (Listed.Sets.clean r).moves a := by
  simp only [index,Vector.getElem_mk,store_out,List.getElem_toArray]
  have h := batch_get (collect r) a
  rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact a.isLt)] at h
  exact (Option.some.inj h).trans (menu_out _)

/-- Charge for reading the original row, taking its label reference
and packaging the new row. The vector is shared across all targets. -/
def prepare : Bill (Listed.Row k p q) :=
  let v := index r
  let row : Listed.Row k p q := {
    labels := r.labels
    moves := fun a => v.out[a.val]
    positive := fun a => by
      rw [show v.out[a.val] = _ from index_read r a]
      exact (Listed.Sets.clean r).positive a }
  ⟨row,v.cost+3⟩

theorem prepare_out : (prepare r).out = Listed.Sets.clean r := by
  simp only [prepare,Listed.Sets.clean,Listed.Row.mk.injEq,true_and]
  funext a
  exact index_read r a

theorem prepare_cost :
    (prepare r).cost =
      q*(3*r.weight + 19*Listed.choices r.menus) + 14*Listed.choices r.menus + 10*k + 8 := by
  have aux (as : List (Fin k)) :
      (as.map fun a => (collect r a).cost).sum =
        q*(3*(as.map fun a => Listed.mass (r.moves a)).sum +
          19*(as.map fun a => (r.menus a).val).sum) +
        14*(as.map fun a => (r.menus a).val).sum + 3*as.length := by
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp only [collect,menu_cost,Listed.Row.menus,List.map_cons,List.sum_cons,
        List.length_cons,Nat.mul_add]
      omega
  simp only [prepare,index,batch_cost,(store_spec ..).2,batch_out,List.length_map,
    sum,aux,List.length_finRange,
    Listed.Row.weight,Listed.choices]
  omega

end ATL.Encoding.Guarded.FromATS.Canonical
