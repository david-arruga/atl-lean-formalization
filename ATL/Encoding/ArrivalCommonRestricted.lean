import ATL.Encoding.ArrivalCommonOrderHalt

/-! Generate exactly the profiles belonging to one proposal. Only the
chosen move is enumerated at the distinguished coordinate. The proof
preserves the original lexicographic order, including empty tails. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted
variable {k : Nat}

def fiber : {k : Nat} → (d : Menus k) → (a : Fin k) → Fin (d a).val → List (Joint d)
  | 0,_,a => Fin.elim0 a
  | _+1,d,a => Fin.cases (motive := fun a => Fin (d a).val → List (Joint d))
    (fun i => (fullProfiles (tailMenus d)).map (joinMove (d := d) i))
    (fun b i =>
      let tails := fiber (tailMenus d) b i
      (List.finRange (d 0).val).flatMap fun c => tails.map (joinMove (d := d) c)) a

theorem single {α : Type} {n : Nat} (i : Fin n) (l : List (Fin n)) (f : Fin n → List α)
    (h : l.Nodup) :
    (l.flatMap fun a => if a = i then f a else []) = if i ∈ l then f i else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,ih nd]
    by_cases e : a = i
    · subst a; simp [ne]
    · simp [e,Ne.symm e]

theorem zero (d : Menus (k+1)) (i : Fin (d 0).val) :
    (fullProfiles d).filter (fun j => decide (j 0 = i)) =
      (fullProfiles (tailMenus d)).map (joinMove (d := d) i) := by
  let f := fun a => (fullProfiles (tailMenus d)).map (joinMove (d := d) a)
  have e (a) : (f a).filter (fun j => decide (j 0 = i)) = if a = i then f a else [] := by
    unfold f; rw [List.filter_map]
    change ((fullProfiles (tailMenus d)).filter (fun _ => decide (a = i))).map _ = _
    by_cases eq : a = i <;> simp [eq]
    exact congrArg _ (List.filter_eq_self.mpr fun _ _ => rfl)
  rw [fullProfiles_succ,List.filter_flatMap]
  change ((List.finRange _).flatMap fun a => (f a).filter _) = f i
  simp only [e]
  rw [single i _ f (List.nodup_finRange _),if_pos (List.mem_finRange _)]

theorem order (d : Menus k) (a : Fin k) (i : Fin (d a).val) :
    fiber d a i = (fullProfiles d).filter (fun j => decide (j a = i)) := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    cases a using Fin.cases with
    | zero => exact (zero d i).symm
    | succ b =>
      rw [fullProfiles_succ,List.filter_flatMap]
      simp only [fiber,Fin.cases_succ,List.filter_map,Function.comp_def,joinMove]
      apply congrArg (fun f => (List.finRange (d 0).val).flatMap f)
      funext a
      erw [ih (tailMenus d) b i]
      rfl

variable (x : GameInput) (s : State x) (a : Player x)

def cell (i : Act x s a) :=
  (fiber (x.rows s).menus a i).map (Direct.address x s)

theorem cell_eq (i : Act x s a) : cell x s a i = proposal x s a i := by
  unfold cell
  erw [order (x.rows s).menus a i,funext (Direct.address_eq x s)]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted
