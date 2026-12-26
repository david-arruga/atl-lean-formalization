import ATL.Satisfiability.TreePlan

/-! List encodings for the two sets and the family of direction
relations. Repeated state names need no canonical ordering. -/
namespace ATL.AlternatingTree
variable {Q L : Type} {d : Nat}

structure Cell (Q : Type) where
  onSet : List Q
  waitSet : List Q

namespace Cell
def view (x : Cell Q) : Pair Q := ⟨(· ∈ x.onSet),(· ∈ x.waitSet)⟩
def add (q : Q) (x : Cell Q) := Cell.mk (q :: x.onSet) x.waitSet
def owe (q : Q) (x : Cell Q) := Cell.mk (q :: x.onSet) (q :: x.waitSet)

def codes : List Q → List (Cell Q)
  | [] => [⟨[],[]⟩]
  | q :: qs =>
    let t := codes qs
    t ++ t.map (add q) ++ t.map (owe q)

theorem count (l : List Q) : (codes l).length = 3 ^ l.length := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [codes,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem size (l : List Q) (x : Cell Q) (h : x ∈ codes l) :
    x.onSet.length ≤ l.length ∧ x.waitSet.length ≤ l.length := by
  induction l generalizing x with
  | nil => simp [codes] at h; simp [h]
  | cons q qs ih =>
    simp only [codes,List.mem_append,List.mem_map] at h
    rcases h with (h|⟨y,h,rfl⟩)|⟨y,h,rfl⟩
    · have := ih x h
      simp only [List.length_cons]; omega
    · have := ih y h
      simp only [add,List.length_cons]; omega
    · have := ih y h
      simp only [owe,List.length_cons]; omega

theorem extensional {a b : Pair Q} (onEq : ∀ q, a.active q ↔ b.active q)
    (waitEq : ∀ q, a.due q ↔ b.due q) : a = b := by
  cases a; cases b
  exact congrArg (fun z => Pair.mk z _ ) (funext fun q => propext (onEq q)) |>.trans
    (congrArg (Pair.mk _) (funext fun q => propext (waitEq q)))

theorem complete (l : List Q) (p : Pair Q) (sub : ∀ q, p.active q → q ∈ l)
    (due : ∀ q, p.due q → p.active q) : ∃ c ∈ codes l, c.view = p := by
  induction l generalizing p with
  | nil =>
    have off (q) (a : p.active q) := List.not_mem_nil (sub q a)
    exact ⟨⟨[],[]⟩,List.mem_cons_self,extensional (fun q => iff_of_false List.not_mem_nil (off q))
      (fun q => iff_of_false List.not_mem_nil (fun h => off q (due q h)))⟩
  | cons q qs ih =>
    let tail := Pair.mk (fun t => p.active t ∧ t ≠ q) (fun t => p.due t ∧ t ≠ q)
    obtain ⟨c,m,h⟩ := ih tail
      (fun t b => (List.mem_cons.mp (sub t b.1)).resolve_left b.2)
      (fun t b => ⟨due t b.1,b.2⟩)
    have a (t) : t ∈ c.onSet ↔ p.active t ∧ t ≠ q :=
      Iff.of_eq (congrArg (fun z => z.active t) h)
    have b (t) : t ∈ c.waitSet ↔ p.due t ∧ t ≠ q :=
      Iff.of_eq (congrArg (fun z => z.due t) h)
    rw [codes]
    by_cases w : p.due q
    · have := due q w
      refine ⟨owe q c,List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩),?_⟩
      apply extensional <;> simp only [view,owe,List.mem_cons,a,b] <;> grind
    by_cases u : p.active q
    · refine ⟨add q c,List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨c,m,rfl⟩)),?_⟩
      apply extensional <;> simp only [view,add,List.mem_cons,a,b] <;> grind
    · refine ⟨c,List.mem_append_left _ (List.mem_append_left _ m),?_⟩
      apply extensional <;> simp only [view,a,b] <;> grind

end Cell

def cross {X Y : Type} (xs : List X) (ys : List Y) :=
  xs.flatMap fun x => ys.map (x, ·)

theorem cross_size {X Y : Type} (xs : List X) (ys : List Y) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change ((ys.map (x, ·)) ++ cross xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem cross_mem {X Y : Type} {xs : List X} {ys : List Y} {x : X} {y : Y} :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [cross]

abbrev Table (Q : Type) (d : Nat) := List (Q × Fin d × Q)

def family (t : Table Q d) : Family Q d := fun q z => (q,z) ∈ t

def triples (qs : List Q) (d : Nat) := cross qs (cross (List.finRange d) qs)

def choices (qs : List Q) (ls : List L) (d : Nat) :=
  cross ls (subsets (triples qs d))

theorem choice_count (qs : List Q) (ls : List L) (d : Nat) :
    (choices qs ls d).length = ls.length * 2 ^ (qs.length * (d * qs.length)) := by
  rw [choices,cross_size,subsets_length,triples,cross_size,cross_size,List.length_finRange]

theorem choices_complete {M : Machine L Q d} {p : Pair Q} {a : L} {R : Family Q d}
    (v : M.valid p) (h : M.legal p a R) :
    ∃ t, (a,t) ∈ choices M.states M.alphabet d ∧ family t = R := by
  classical
  let test := fun z : Q × Fin d × Q => decide (R z.1 z.2)
  refine ⟨_,cross_mem.mpr ⟨M.covers a,filter_mem_subsets _ test⟩,?_⟩
  funext q z
  apply propext
  simp only [family,List.mem_filter,test,decide_eq_true_eq,and_iff_right_iff_imp]
  intro b
  obtain ⟨i,t⟩ := z
  exact cross_mem.mpr ⟨v.1 q (h.2 q _ b).1,
    cross_mem.mpr ⟨List.mem_finRange _,(h.2 q _ b).2⟩⟩

end ATL.AlternatingTree
