import ATL.Satisfiability.HintikkaTableau

/-! A finite search space for all state and prestate sets, including
labels obtained by different choices of order. Lists can have repetitions.
This counts labels, not machine steps. -/
namespace ATL.Hintikka.Tableau
variable {X : Type} {n : Nat} {P : Type}

def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: xs => masks xs ++ (masks xs).map (fun D y => y = x ∨ D y)

theorem masks_length (l : List X) : (masks l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [masks,List.length_append,List.length_map,List.length_cons,
      Nat.pow_succ,ih]; omega

theorem mem_masks (l : List X) (D : X → Prop) (h : ∀ x, D x → x ∈ l) : D ∈ masks l := by
  induction l generalizing D with
  | nil =>
    have e : D = fun _ => False :=
      funext fun x => propext ⟨fun d => List.not_mem_nil (h x d),False.elim⟩
    rw [e]
    exact List.mem_cons_self
  | cons x xs ih =>
    rw [masks,List.mem_append]
    by_cases c : D x
    · have r := ih (fun y => D y ∧ y ≠ x)
        (fun y e => (List.mem_cons.mp (h y e.1)).resolve_left e.2)
      exact .inr (List.mem_map.mpr ⟨_,r,by funext y; apply propext; grind⟩)
    · exact .inl (ih D (fun y d => (List.mem_cons.mp (h y d)).resolve_left
        (fun e => c (e ▸ d))))

inductive Pre (f : Form (Fin n) P) (p : P) : Label n P → Prop where
  | root : Pre f p (· = f)
  | next {D} : Generated f p D → consistent D → (o : Order D) → (v : o.Profile) →
      Pre f p (o.prestate p v)

theorem common_bound (f : Form (Fin n) P) (p : P) :
    ∃ l : List (Label n P), l.length ≤ 2 ^ (11 * size f + 9) ∧
      ∀ D, Generated f p D ∨ Pre f p D → D ∈ l := by
  refine ⟨masks (vocabulary f p),?_,?_⟩
  · rw [masks_length]
    exact Nat.pow_le_pow_right (by decide) (bound_length f p)
  · intro D h
    apply mem_masks
    rcases h with g|g
    · exact bounded g
    cases g with
    | root =>
      intro x e
      rw [e]
      exact List.mem_append_left _ (signs f).1
    | next h _ o v => exact o.pre_bound (enough f p) (bounded h) (serial_allowed f p) v

theorem distinct_bound (f : Form (Fin n) P) (p : P) (r : List (Label n P))
    (d : r.Nodup) (valid : ∀ D ∈ r, Generated f p D ∨ Pre f p D) :
    r.length ≤ 2 ^ (11 * size f + 9) := by
  obtain ⟨l,b,m⟩ := common_bound f p
  apply Nat.le_trans _ b
  classical
  have sub : ∀ x ∈ r, x ∈ l := fun x h => m x (valid x h)
  clear valid m b
  induction r generalizing l with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    obtain ⟨a,k⟩ := List.nodup_cons.mp d
    have e := sub x List.mem_cons_self
    have h := ih k (l.erase x) (fun y z =>
      (List.mem_erase_of_ne (show y ≠ x from fun eq => a (eq ▸ z))).mpr (sub y (.tail _ z)))
    rw [List.length_erase_of_mem e] at h
    have := List.length_pos_of_mem e
    simp only [List.length_cons]
    omega

end ATL.Hintikka.Tableau
