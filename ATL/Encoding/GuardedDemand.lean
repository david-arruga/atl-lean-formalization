import ATL.Encoding.GuardedDistance

/-! A pass is the only action allowing the zero outcome. A destination tagged
by the requester must have the requested value. Different guarantees
for the same player cannot be achieved by a common move, because
the other players can pass. -/
namespace ATL.Encoding.Guarded.Priority
variable {k d : Nat}

theorem selected (f : Fin k → Nat) (xs : List (Request k d))
    (h : ∃ w ∈ xs, f w.1 = w.2.val) :
    ∃ w ∈ xs, f w.1 = w.2.val ∧ choose f 0 (xs.map rule) = tag w := by
  induction xs with
  | nil => simp at h
  | cons w xs ih =>
    simp only [List.map_cons,rule,choose,Guard.eval,beq_iff_eq]
    split
    · rename_i e; exact ⟨w,.head _,e,rfl⟩
    · rename_i e
      have g : ∃ t ∈ xs, f t.1 = t.2.val := by
        obtain ⟨t,m,v⟩ := h
        rcases List.mem_cons.mp m with a | a
        · exact False.elim (e (a ▸ v))
        · exact ⟨t,a,v⟩
      obtain ⟨t,m,u,v⟩ := ih g
      exact ⟨t,.tail _ m,u,v⟩

theorem none_selected (f : Fin k → Nat) (xs : List (Request k d))
    (h : ∀ w ∈ xs, f w.1 ≠ w.2.val) : choose f 0 (xs.map rule) = 0 := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [List.map_cons,rule,choose,Guard.eval,beq_iff_eq,if_neg (h w (.head _))]
    exact ih fun t m => h t (.tail _ m)

def demand (a : Fin k) (v : Fin (d+1)) (s : Location k d) :=
  (s = 0 → v.val = d) ∧ ∀ u, s = tag (a,u) → u.val = v.val

def alone (a : Fin k) := fun i => i = a

theorem can (hk : 0 < k) (a : Fin k) (v : Fin (d+1)) :
    (world d hk).cpre (alone a) (demand a v) 0 := by
  refine ⟨fun _ _ => v,?_⟩
  intro j eq
  let f := fun i => ((j i : Fin (d+1))).val
  have act : f a = v.val := congrArg Fin.val (eq a rfl)
  change demand a v (choose f 0 ((options k d).map rule))
  by_cases hit : ∃ w ∈ options k d, f w.1 = w.2.val
  · obtain ⟨w,_,h,e⟩ := selected f _ hit
    rw [e]
    refine ⟨fun z => False.elim (marked _ z),fun u g => ?_⟩
    have p := injective _ _ g
    subst w
    exact h.symm.trans act
  · have pass : v.val = d := by
      by_cases l : v.val < d
      · exact False.elim (hit ⟨(a,⟨v.val,l⟩),available _,act⟩)
      · omega
    rw [none_selected _ _ fun w m g => hit ⟨w,m,g⟩]
    exact ⟨fun _ => pass,fun u g => False.elim (marked _ g.symm)⟩

theorem incompatible (hk : 0 < k) (a : Fin k) (v u : Fin (d+1))
    (h : (world d hk).cpre (alone a) (fun s => demand a v s ∧ demand a u s) 0) : v = u := by
  obtain ⟨m,e⟩ := h
  let j : Fin k → Fin (d+1) :=
    fun i => if i = a then m a rfl else ⟨d,Nat.lt_succ_self _⟩
  have ext (i : Fin k) (g : alone a i) : j i = m i g := by
    change i = a at g
    subst i
    exact if_pos rfl
  let f := fun i => (j i).val
  have h := e j ext
  change demand a v (choose f 0 ((options k d).map rule)) ∧
    demand a u (choose f 0 ((options k d).map rule)) at h
  by_cases hit : ∃ w ∈ options k d, f w.1 = w.2.val
  · obtain ⟨⟨b,c⟩,_,act,eq⟩ := selected f _ hit
    have same : b = a := by
      by_cases z : b = a
      · exact z
      · change f b = c.val at act
        have ep : j b = (⟨d,Nat.lt_succ_self _⟩ : Fin (d+1)) := if_neg z
        have hit : d = c.val := (congrArg Fin.val ep).symm.trans act
        omega
    subst b
    exact Fin.ext ((h.1.2 c eq).symm.trans (h.2.2 c eq))
  · have e := none_selected f (options k d) fun w m g => hit ⟨w,m,g⟩
    exact Fin.ext ((h.1.1 e).trans (h.2.1 e).symm)

end ATL.Encoding.Guarded.Priority
