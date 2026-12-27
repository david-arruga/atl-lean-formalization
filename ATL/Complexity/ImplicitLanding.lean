import ATL.Complexity.ImplicitChallenge

/-! A challenged position checks presence first, then its signed earlier answer. The last challenge tests the negated CNF. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

abbrev Node (p : Nat) := Fin (p+p+2)
def root (r : Fin p) : Node p := ⟨r.val,by omega⟩
def neg (r : Fin p) : Node p := ⟨p+r.val,by omega⟩
def yes (p : Nat) : Node p := ⟨p+p,by omega⟩
def no (p : Nat) : Node p := ⟨p+p+1,by omega⟩

def flag (h : p+p ≤ m) (i : Fin p) : Fin m := ⟨i.val,by omega⟩
def prior (h : p+p ≤ m) (i : Fin p) : Fin m := ⟨p+i.val,by omega⟩

def target (r i : Fin p) (b : Bool) : Node p :=
  if i.val < r.val then if b then root i else neg i else if b then no p else yes p

def land (h : p+p ≤ m) (r i : Fin p) (v : Fin m → Bool) : Node p :=
  if v (flag h i) == ATSSequential.present r i then target r i (v (prior h i)) else no p

def group (h : p+p ≤ m) (r i : Fin p) : Rules (m+1) (p+p+2) :=
  let check := Guard.atom (Fin.last m) i.val
  [(.conj check (.neg (.atom (flag h i).castSucc (ATSSequential.present r i).toNat)),no p),
   (.conj check (.atom (prior h i).castSucc 1),target r i true),
   (check,target r i false)]

theorem group_eq (h : p+p ≤ m) (r i : Fin p) (v : Fin m → Bool) (t : Fin (p+1))
    (d : Node p) (xs : Rules (m+1) (p+p+2)) :
    choose (Guarded.values (move v t)) d (group h r i ++ xs) =
      if t.val = i.val then land h r i v else choose (Guarded.values (move v t)) d xs := by
  by_cases e : t.val = i.val
  · cases b : v (flag h i) <;> cases f : ATSSequential.present r i <;>
      cases g : v (prior h i) <;>
      simp [group,choose,Guard.eval,Guarded.values,atLast,atBit,e,b,f,g,land]
  · simp [group,choose,Guard.eval,Guarded.values,atLast,e]

theorem challenge (h : p+p ≤ m) (r : Fin p) (v : Fin m → Bool) (t : Fin (p+1))
    (d : Node p) (xs : Rules (m+1) (p+p+2)) (is : List (Fin p)) :
    choose (Guarded.values (move v t)) d (is.flatMap (group h r) ++ xs) =
      if e : t.val < p then
        if ⟨t.val,e⟩ ∈ is then land h r ⟨t.val,e⟩ v else choose (Guarded.values (move v t)) d xs
      else choose (Guarded.values (move v t)) d xs := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.append_assoc,group_eq,ih]
    by_cases b : t.val < p
    · simp only [dif_pos b,List.mem_cons,Fin.ext_iff]
      by_cases e : t.val = i.val <;> simp [e]
    · simp [b,show t.val ≠ i.val by omega]

def program (h : p+p ≤ m) (f : CNF.Form m) (r : Fin p) : Guarded.Program (m+1) (p+p+2) :=
  ⟨(List.finRange p).flatMap (group h r) ++ [(raiseGuard (Boolean.guard (Projection.reject f)),yes p)],no p⟩

theorem resolve (h : p+p ≤ m) (f : CNF.Form m) (r : Fin p) (v : Fin m → Bool) (t : Fin (p+1)) :
    (program h f r).run (move v t) =
      if e : t.val < p then land h r ⟨t.val,e⟩ v
      else if Boolean.satisfy (Projection.reject f) v then yes p else no p := by
  unfold program Guarded.Program.run
  rw [challenge]
  simp [choose,eval,Boolean.realizes]

end ATL.Complexity.Implicit.Hard
