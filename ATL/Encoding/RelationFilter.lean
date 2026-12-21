import ATL.Encoding.ProfileTable

/-! Stable coordinate filters on the canonical profile stream. The
first player varies slowest. Coordinates may have singleton domains. -/
namespace ATL.Encoding.Listed.Relation.VM.Group
open FiniteCGS

variable {k : Nat}
abbrev Move (d : Fin k → Nat) := (i : Fin k) → Fin (d i)
abbrev Options (d : Fin k → Nat) := (i : Fin k) → List (Fin (d i))

def canonical (d : Fin k → Nat) := profiles d (fun i => List.finRange (d i))

def check {d : Fin k → Nat} (f : (i : Fin k) → Fin (d i) → Bool) (x : Move d) :=
  (List.finRange k).all fun i => f i (x i)

theorem filtered {α β : Type} (p : α → Bool) (l : List α) (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

theorem distribute (d : Fin k → Nat) (f : (i : Fin k) → Fin (d i) → Bool) :
    (canonical d).filter (check f) = profiles d (fun i => (List.finRange (d i)).filter (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let e := fun i : Fin k => d i.succ
    let h := fun i : Fin k => f i.succ
    have g := ih e h
    unfold canonical
    rw [profiles,profiles,List.filter_flatMap,filtered]
    apply congrArg (fun z => (List.finRange (d 0)).flatMap z)
    funext a
    rw [List.filter_map]
    have eq : (check f ∘ (fun x : Move e => (Fin.cases (motive := fun i => Fin (d i)) a x))) =
        (fun x => f 0 a && check h x) := by
      funext x
      simp only [Function.comp_apply,check,List.finRange_succ,List.all_cons,List.all_map,
        Fin.cases_zero,Fin.cases_succ,Function.comp_def,h]
    rw [eq]
    cases z : f 0 a <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
    · simp
    · exact congrArg (List.map _) g

theorem transform (d : Fin k → Nat) (a : Options d)
    (f : (i : Fin k) → Fin (d i) → Fin (d i)) :
    (profiles d a).map (fun x i => f i (x i)) =
      profiles d (fun i => (a i).map (f i)) := by
  induction k with
  | zero =>
    simp only [profiles,List.map_cons,List.map_nil]
    congr 2
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [profiles,profiles,List.map_flatMap,List.flatMap_map]
    apply congrArg (fun z => (a 0).flatMap z)
    funext v
    have g := ih (fun i => d i.succ) (fun i => a i.succ) (fun i => f i.succ)
    simp only [← g,List.map_map]
    apply congrArg (fun z => (profiles (fun i : Fin k => d i.succ) (fun i => a i.succ)).map z)
    funext x i
    cases i using Fin.cases <;> rfl

theorem select {n : Nat} (i : Fin n) : (List.finRange n).filter (fun j => j == i) = [i] := by
  suffices ∀ xs : List (Fin n), xs.Nodup → i ∈ xs → xs.filter (fun j => j == i) = [i] from
    this _ (List.nodup_finRange _) (List.mem_finRange _)
  intro xs h m
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp h
    by_cases b : a = i
    · subst a
      have u : xs.filter (fun j => j == i) = [] :=
        List.filter_eq_nil_iff.mpr (by intro j r; simp; intro t; exact e (t ▸ r))
      simp [u]
    · simp [b,ih g ((List.mem_cons.mp m).resolve_left (Ne.symm b))]

end ATL.Encoding.Listed.Relation.VM.Group
