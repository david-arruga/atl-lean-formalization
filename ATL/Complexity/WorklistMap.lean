import ATL.Game.IndexedWorklist

/-! A change of numbers need not preserve queue order. Show that
a map preserving both ownership and the successor relation in both
directions sends every attracted vertex to an attracted vertex. -/
namespace ATL.Complexity.WorklistMap
open Attractor Attractor.Indexed

variable {n m : Nat}
abbrev Edges (n : Nat) := List (Fin n × Fin n)
variable (e : Edges n) (o t : Fin n → Bool)
def rest := remaining (List.finRange n) (build e).succ (build e).pred o t

theorem reverse (i j : Fin n) (h : j ∈ (build e).succ i) : i ∈ (build e).pred j := by
  have p := build_counts e i j
  exact List.count_pos_iff.mp (by rw [p.2,← p.1]; exact List.count_pos_iff.mpr h)

theorem closed (i : Fin n) (h : eligible (build e).succ o t (rest e o t) i = true) :
    i ∉ rest e o t := by
  have z := run_spec _ _ o t (reverse e) (fun _ => True) (by intros; trivial)
    (List.finRange n) (List.finRange n) (by intros; trivial) (fun _ x _ => x)
  exact fun a => z.2 i a h

theorem adjacent (i j : Fin n) : j ∈ (build e).succ i ↔ (i,j) ∈ e := by
  rw [← List.count_pos_iff,(build_counts e i j).1,List.count_pos_iff]

variable (d : Edges m) (p u : Fin m → Bool) (f : Fin n → Fin m)
theorem maps (own : ∀ i, o i = p (f i)) (goal : ∀ i, t i = u (f i))
    (arcs : ∀ i y, (f i,y) ∈ d ↔ ∃ j, (i,j) ∈ e ∧ f j = y) (i : Fin n)
    (hit : (solve e o t).counters.seen i = true) :
    (solve d p u).counters.seen (f i) = true := by
  have push (todo : List (Fin n)) (marked : ∀ j, j ∉ todo → f j ∉ rest d p u)
      (x : Fin n) (h : eligible (build e).succ o t todo x = true) : f x ∉ rest d p u := by
    apply closed
    unfold eligible at *
    rw [own,goal] at h
    cases a : p (f x) <;>
      simp only [a,Bool.false_eq_true,if_false,if_true,Bool.or_eq_true,List.any_eq_true,
        List.all_eq_true,decide_eq_true_eq,adjacent] at h ⊢
    · apply h.imp_right
      intro all y mem
      obtain ⟨j,g,rfl⟩ := (arcs _ _).mp mem
      exact marked j (all j g)
    · apply h.imp_right
      rintro ⟨j,g,b⟩
      exact ⟨f j,(arcs _ _).mpr ⟨j,g,rfl⟩,marked j b⟩
  have z := run_spec _ _ o t (reverse e) _ push (List.finRange n) (List.finRange n)
    (fun j h => (h (List.mem_finRange j)).elim) (fun _ x _ => x)
  exact ((solve_spec d p u).2 _).mpr (z.1 i (((solve_spec e o t).2 i).mp hit))

theorem iso (g : Fin m → Fin n) (left : ∀ i, g (f i) = i) (right : ∀ j, f (g j) = j)
    (own : ∀ i, o i = p (f i)) (goal : ∀ i, t i = u (f i))
    (eq : d = e.map (fun x => (f x.1,f x.2))) (i : Fin n) :
    (solve e o t).counters.seen i = (solve d p u).counters.seen (f i) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · apply maps e o t d p u f own goal
    intro x y
    rw [eq]
    constructor
    · intro h
      obtain ⟨⟨j,k⟩,a,b⟩ := List.mem_map.mp h
      have l : f j = f x := congrArg Prod.fst b
      have r : f k = y := congrArg Prod.snd b
      have h := congrArg g l
      rw [left,left] at h
      exact ⟨k,h ▸ a,r⟩
    · rintro ⟨j,h,rfl⟩
      exact List.mem_map.mpr ⟨_,h,rfl⟩
  · intro h
    rw [← left i]
    apply maps d p u e o t g _ _ _ (f i) h
    · intro j; rw [own,right]
    · intro j; rw [goal,right]
    · intro x y
      rw [eq]
      constructor
      · intro a
        exact ⟨f y,List.mem_map.mpr ⟨_,a,by simp [right]⟩,left _⟩
      · rintro ⟨j,a,rfl⟩
        obtain ⟨⟨v,w⟩,b,c⟩ := List.mem_map.mp a
        have l : f v = x := congrArg Prod.fst c
        have r : f w = j := congrArg Prod.snd c
        rwa [← l,← r,left,left]

end ATL.Complexity.WorklistMap
