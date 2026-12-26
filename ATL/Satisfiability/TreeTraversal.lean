import ATL.Satisfiability.TreeGeneration

/-! Eager list loops for the implementation clock. A scan step
reserves three local units for case analysis, combining a Boolean
or testing a predicate, and a possible cons. The final nil costs one.
There is no intermediate list of answers. -/
namespace ATL.AlternatingTree.Work
variable {X Y : Type}

def Pays (b : Bill X) (x : X) (k : Nat) := b.out = x ∧ b.probes ≤ k

theorem Pays.weaken {b : Bill X} {x : X} {k l : Nat}
    (h : Pays b x k) (t : k ≤ l) : Pays b x l := ⟨h.1,Nat.le_trans h.2 t⟩

theorem Pays.thenDo {b : Bill X} {x : X} {k l : Nat} {f : X → Bill Y} {y : Y}
    (h : Pays b x k) (t : Pays (f x) y l) : Pays (b.bind f) y (k+l) := by
  simp only [Pays,Bill.bind,h.1]
  exact ⟨t.1,Nat.add_le_add h.2 t.2⟩

def join (a b : Bill Bool) : Bill Bool := ⟨a.out && b.out,a.probes + b.probes + 1⟩

theorem Pays.join {a b : Bill Bool} {x y : Bool} {k l : Nat}
    (h : Pays a x k) (t : Pays b y l) : Pays (Work.join a b) (x && y) (k+l+1) :=
  ⟨by simp only [Work.join,h.1,t.1],Nat.succ_le_succ (Nat.add_le_add h.2 t.2)⟩

def loop (s k : Nat) := s * (k+3) + 1

def reduce (every : Bool) (f : X → Bill Bool) : List X → Bill Bool
  | [] => ⟨every,1⟩
  | x :: l =>
    let a := f x
    let b := reduce every f l
    ⟨if every then a.out && b.out else a.out || b.out,a.probes + b.probes + 3⟩

def keep (f : X → Bill Bool) : List X → Bill (List X)
  | [] => ⟨[],1⟩
  | x :: l =>
    let a := f x
    let b := keep f l
    ⟨if a.out then x :: b.out else b.out,a.probes + b.probes + 3⟩

variable {xs : List X} {f : X → Bill Bool} {g : X → Bool} {s k : Nat}

theorem loop_step {a b l : Nat} (u : a ≤ k) (v : b ≤ loop l k) :
    a + b + 3 ≤ loop (l+1) k := by
  simp only [loop,Nat.succ_mul] at *
  omega

theorem reduce_spec (every : Bool) (len : xs.length ≤ s)
    (test : ∀ x ∈ xs, Pays (f x) (g x) k) :
    Pays (reduce every f xs) (if every then xs.all g else xs.any g) (loop s k) := by
  suffices t : Pays (reduce every f xs) (if every then xs.all g else xs.any g)
      (loop xs.length k) from t.weaken (Nat.succ_le_succ (Nat.mul_le_mul_right _ len))
  clear len
  induction xs with
  | nil => cases every <;> simp [Pays,reduce,loop]
  | cons x l ih =>
    have u := test x List.mem_cons_self
    have v := ih (fun y h => test y (.tail _ h))
    refine ⟨?_,loop_step u.2 v.2⟩
    cases every <;> simp [reduce,u.1,v.1]

theorem all_spec (len : xs.length ≤ s) (test : ∀ x ∈ xs, Pays (f x) (g x) k) :
    Pays (reduce true f xs) (xs.all g) (loop s k) := reduce_spec true len test

theorem any_spec (len : xs.length ≤ s) (test : ∀ x ∈ xs, Pays (f x) (g x) k) :
    Pays (reduce false f xs) (xs.any g) (loop s k) := reduce_spec false len test

theorem keep_spec (len : xs.length ≤ s) (test : ∀ x ∈ xs, Pays (f x) (g x) k) :
    Pays (keep f xs) (xs.filter g) (loop s k) := by
  suffices t : Pays (keep f xs) (xs.filter g) (loop xs.length k) from
    t.weaken (Nat.succ_le_succ (Nat.mul_le_mul_right _ len))
  clear len
  induction xs with
  | nil => simp [Pays,keep,loop]
  | cons x l ih =>
    have u := test x List.mem_cons_self
    have v := ih (fun y h => test y (.tail _ h))
    exact ⟨by simp only [keep,u.1,v.1,List.filter_cons],loop_step u.2 v.2⟩

end ATL.AlternatingTree.Work
