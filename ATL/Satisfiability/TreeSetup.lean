import ATL.Satisfiability.TreeTraversal

/-! Prepare all choices and cells once, including directions even for
an empty alphabet. Validity uses the inclusion invariants of the codes,
so only acceptance of pending states needs a runtime test. -/
namespace ATL.AlternatingTree.Generate
open Work
variable {Q L : Type} {d : Nat}

def edges (qs : List Q) (ds : List (Fin d)) : Bill (List (Q × Fin d × Q)) :=
  (product qs ds).bind fun ys => product ys qs

def productCost (x y : Nat) := x * (5*y + 3) + 1
def edgeCost (h d : Nat) := productCost d h + productCost h (d*h)

theorem edges_spec (qs : List Q) (d : Nat) :
    Pays (edges qs (List.finRange d)) (triples qs d) (edgeCost qs.length d) := by
  simp only [Pays,edges,Bill.bind,(product_spec ..).1,(product_spec ..).2,
    List.length_finRange,cross_size,triples,edgeCost,productCost,Nat.le_refl,and_self]

def actions (qs : List Q) (ls : List L) (ds : List (Fin d)) :
    Bill (List (L × Table Q d)) :=
  (edges qs ds).bind fun es => (selections es).bind fun ts => product ts ls

def selectCost (r : Nat) := 5 * 2^r + 3*r
def actionCost (h l d : Nat) :=
  let r := h * (d*h)
  edgeCost h d + (selectCost r + productCost l (2^r))

theorem actions_spec (qs : List Q) (ls : List L) (d : Nat) :
    Pays (actions qs ls (List.finRange d)) (choices qs ls d)
      (actionCost qs.length ls.length d) := by
  apply (edges_spec qs d).thenDo
  have a := selections_spec (triples qs d)
  have b : (triples qs d).length = qs.length * (d * qs.length) := by
    rw [triples,cross_size,cross_size,List.length_finRange]
  rw [b] at a
  refine Pays.thenDo (x := subsets (triples qs d)) ⟨a.1,?_⟩ ?_
  · unfold selectCost
    omega
  · have u := product_spec (subsets (triples qs d)) ls
    rw [subsets_length,b] at u
    exact ⟨u.1,Nat.le_of_eq u.2⟩

theorem included {qs : List Q} {c : Cell Q} (m : c ∈ Cell.codes qs) :
    (∀ x ∈ c.onSet, x ∈ qs) ∧ (∀ x ∈ c.waitSet, x ∈ c.onSet) := by
  induction qs generalizing c with
  | nil => simp [Cell.codes] at m; simp [m]
  | cons a l ih =>
    simp only [Cell.codes,List.mem_append,List.mem_map] at m
    rcases m with (m|⟨b,h,rfl⟩)|⟨b,h,rfl⟩
    · exact ⟨fun x p => .tail _ ((ih m).1 x p),(ih m).2⟩
    · have := ih h
      simp only [Cell.add,List.mem_cons]
      grind
    · have := ih h
      simp only [Cell.owe,List.mem_cons]
      grind

def live (good : Q → Bool) (c : Cell Q) :=
  reduce true (fun q => (⟨!good q,2⟩ : Bill Bool)) c.waitSet

variable [DecidableEq Q] (D : Data L Q d)

theorem live_spec (c : Cell Q) (m : c ∈ Cell.codes D.states) :
    Pays (live D.good c) (D.validB c) (loop D.states.length 2) := by
  have a := included m
  have e : D.validB c = c.waitSet.all (fun q => !D.good q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Data.validB,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
    exact ⟨fun h q u => (h.2 q u).2,fun h => ⟨a.1,fun q u => ⟨a.2 q u,h q u⟩⟩⟩
  rw [e]
  exact all_spec (Cell.size _ _ m).2 (fun _ _ => ⟨rfl,Nat.le_refl _⟩)

def count : List Q → Bill Nat
  | [] => ⟨0,1⟩
  | _ :: l =>
    let t := count l
    ⟨t.out+1,t.probes+2⟩

omit [DecidableEq Q] in
theorem count_spec (xs : List Q) :
    (count xs).out = xs.length ∧ (count xs).probes = 2*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    simp only [count,ih.1,ih.2,List.length_cons,true_and]
    omega

/-- Count the full list before filtering to obtain the iteration fuel. -/
def domain (qs : List Q) (good : Q → Bool) :=
  (cells qs).bind fun cs =>
    let size := count cs
    let ok := keep (live good) cs
    (⟨(size.out,ok.out),size.probes + ok.probes + 1⟩ : Bill _)

def domainCost (h : Nat) :=
  (15 * 3^h + 10*h) + (2 * 3^h + 1 + loop (3^h) (loop h 2) + 1)

theorem domain_spec :
    Pays (domain D.states D.good) (3 ^ D.states.length,D.domain) (domainCost D.states.length) := by
  have a := cells_spec D.states
  refine Pays.thenDo (x := Cell.codes D.states) ⟨a.1,?_⟩ ?_
  · have := a.2
    omega
  · have t := count_spec (Cell.codes D.states)
    rw [Cell.count] at t
    have u := keep_spec (Nat.le_of_eq (Cell.count D.states)) (live_spec D)
    exact ⟨Prod.ext t.1 u.1,Nat.succ_le_succ (Nat.add_le_add (Nat.le_of_eq t.2) u.2)⟩

end ATL.AlternatingTree.Generate
