import ATL.Complexity.Adjacent

/-! Silent movement between neighbouring markers in a bank of registers. -/
namespace ATL.Complexity.RegisterMove
open Transducer BinaryCounter Adjacent

/-- Rewriting the marked digits and delimiter leaves the tape unchanged. -/
def Stores (t : Tape) (p : Nat) (bs : List Bool) : Prop := layout p bs t = t

/-- Each slot has the allocated width but may hold its own digits. -/
def Valid (c r : Nat) (w : List Bool) (t : Tape) : Prop :=
  ∀ j < r, ∃ bs, bs.length = widthAt c w ∧ Stores t (offset c j w) bs

private theorem local_body (p : Nat) (bs : List Bool) (t u : Tape) (j : Nat)
    (lo : p ≤ j) (hi : j ≤ p+bs.length) : body p bs t j = body p bs u j := by
  induction bs generalizing p t u with
  | nil =>
    simp only [List.length_nil] at hi
    simp [body,put,show j = p by omega]
  | cons b bs ih =>
    rw [body,body]
    simp only [List.length_cons] at hi
    by_cases h : j = p
    · subst j
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _)),
        outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    exact ih _ _ _ (by omega) (by omega)

theorem stores_of_agreement (p : Nat) (bs : List Bool) (t u : Tape)
    (agree : ∀ j, p ≤ j → j ≤ p+bs.length+1 → t j = layout p bs u j) :
    Stores t p bs := by
  unfold Stores
  funext j
  by_cases h : j < p ∨ p+bs.length+1 < j
  · exact frame _ _ _ _ h
  apply Eq.trans (b := layout p bs u j)
  · unfold layout
    by_cases e : j = p
    · subst j
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _)),
        outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    exact local_body _ _ _ _ _ (by omega) (by omega)
  exact (agree j (by omega) (by omega)).symm

theorem bank_valid (c r : Nat) (w : List Bool) : Valid c r w (bank c w r) := by
  intro j hj
  refine ⟨List.replicate (widthAt c w) false,List.length_replicate,
    stores_of_agreement _ _ _ (bank c w j) ?_⟩
  intro x _ hi
  rw [List.length_replicate] at hi
  rw [stable c (j+1) r w x (by rw [stride]; omega) hj,bank]

/-- Exactly the endpoints are markers, even when the sole interior
cell is a blank delimiter. -/
structure Neighbours (t : Tape) (p q : Nat) : Prop where
  lt : p < q
  left : t p = .work 0
  right : t q = .work 0
  inside : ∀ j, p < j → j < q → t j ≠ .work 0

private theorem no_marker (p : Nat) (bs : List Bool) (t : Tape) (j : Nat)
    (lo : p ≤ j) (hi : j ≤ p+bs.length) : body p bs t j ≠ .work 0 := by
  induction bs generalizing p t with
  | nil =>
    simp only [List.length_nil] at hi
    simp [body,put,show j = p by omega]
  | cons b bs ih =>
    rw [body]
    simp only [List.length_cons] at hi
    by_cases h : j = p
    · subst j
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    exact ih _ _ (by omega) (by omega)

variable {w : List Bool} {c r p q : Nat} {t : Tape}

theorem Stores.marker {bs : List Bool} (h : Stores t p bs) : t p = .work 0 := by
  unfold Stores at h
  rw [← h,layout,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]

theorem Valid.neighbours (h : Valid c r w t) (j : Nat) (hj : j+1 < r) :
    Neighbours t (offset c j w) (offset c (j+1) w) := by
  obtain ⟨bs,len,left⟩ := h j (by omega)
  obtain ⟨_,_,right⟩ := h (j+1) hj
  refine ⟨by rw [stride]; omega,left.marker,right.marker,?_⟩
  intro x lo hi
  rw [stride] at hi
  unfold Stores at left
  rw [← left,layout]
  exact no_marker _ _ _ _ lo (by omega)

def direction (right : Bool) : Motion := if right then .right else .left

/-- Leave the current marker, scan until the next marker and halt there. -/
def seek (right : Bool) : Transducer 3 1 where
  start := 0
  halt a := a == 2
  transition a _ s :=
    if a = 1 ∧ s = .work 0 then ⟨2,.stay,s,.stay,none⟩
    else ⟨1,.stay,s,direction right,none⟩

variable (i : Position w)

private theorem tick_move (d : Bool) (a : Fin 3) (x : Nat) (t : Tape)
    (live : a ≠ 2) (h : ¬ (a = 1 ∧ t x = .work 0)) :
    (seek d).tick (cell i a x t) = (cell i 1 (move x (direction d)) t,none) := by
  have keep : (fun j => if j = x then t x else t j) = t := by
    funext j
    by_cases e : j = x <;> simp [e]
  simp [tick,cell,seek,live,h,shift,keep]

private theorem tick_stop (d : Bool) (x : Nat) (t : Tape) (e : t x = .work 0) :
    (seek d).tick (cell i 1 x t) = (cell i 2 x t,none) := by
  have keep : (fun j => if j = x then Symbol.work (0 : Fin 1) else t j) = t := by
    funext j
    by_cases h : j = x <;> simp [h,e]
  simp [tick,cell,seek,e,shift,move,keep]


theorem to_right (h : Neighbours t p q) :
    Silent (seek true) p q (cell i 0 p t) (cell i 2 q t) := by
  have pq := h.lt
  have scan (n x : Nat) (hx : p < x) (len : x+n = q) :
      Silent (seek true) p q (cell i 1 x t) (cell i 2 q t) := by
    induction n generalizing x with
    | zero =>
      have : x = q := by omega
      subst x
      exact .step (Nat.le_of_lt pq) (Nat.le_refl _) (Nat.le_of_lt pq) (Nat.le_refl _)
        (tick_stop i true q t h.right)
    | succ n ih =>
      refine Silent.trans ?_ (ih (x+1) (by omega) (by omega))
      exact .step (Nat.le_of_lt hx) (show x ≤ q by omega) (show p ≤ x+1 by omega)
        (show x+1 ≤ q by omega) (tick_move i true 1 x t (by decide)
          (fun a => h.inside x hx (by omega) a.2))
  refine Silent.trans ?_ (scan (q-(p+1)) (p+1) (Nat.lt_succ_self _) (by omega))
  exact .step (Nat.le_refl _) (Nat.le_of_lt pq) (Nat.le_succ _) pq
    (tick_move i true 0 p t (by decide) (by simp))

theorem to_left (h : Neighbours t p q) :
    Silent (seek false) p q (cell i 0 q t) (cell i 2 p t) := by
  have pq := h.lt
  have scan (n x : Nat) (hx : x < q) (len : p+n = x) :
      Silent (seek false) p q (cell i 1 x t) (cell i 2 p t) := by
    induction n generalizing x with
    | zero =>
      have : x = p := by omega
      subst x
      exact .step (Nat.le_refl _) (Nat.le_of_lt pq) (Nat.le_refl _) (Nat.le_of_lt pq)
        (tick_stop i false p t h.left)
    | succ n ih =>
      refine Silent.trans ?_ (ih (x-1) (by omega) (by omega))
      exact .step (show p ≤ x by omega) (Nat.le_of_lt hx) (show p ≤ x-1 by omega)
        (show x-1 ≤ q by omega) (tick_move i false 1 x t (by decide)
          (fun a => h.inside x (by omega) hx a.2))
  refine Silent.trans ?_ (scan (q-1-p) (q-1) (by omega) (by omega))
  exact .step (Nat.le_of_lt pq) (Nat.le_refl _) (show p ≤ q-1 by omega)
    (Nat.sub_le _ _) (tick_move i false 0 q t (by decide) (by simp))

abbrev visit := (seek false).chain (seek true)

/-- A visit from the right marker to the left one and back in a single
finite control. The intermediate configuration exposes the handoff. -/
theorem visit_legs (h : Neighbours t p q) :
    Silent visit p q (cell i 0 q t) (cell i 3 p t) ∧
    Silent visit p q (cell i 3 p t) (cell i 5 q t) := by
  constructor
  · exact (to_left i h).transfer (chain_left (seek false) (seek true)) (by
      intro e
      exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control e))
  · exact (to_right i h).transfer (chain_right (seek false) (seek true)) (by
      intro e
      exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control e))

/-- The right marker was already visited at entry. Neither leg can
increase the accumulated space, even with an arbitrary output prefix. -/
theorem visit_run {n : Nat} {M : Transducer n 1} {f : Fin 6 → Fin n}
    (sim : M.Simulates visit f) (h : Neighbours t p q) {s : Nat}
    (entry : M.run w s = cell i (f 0) q t) :
    ∃ a b, s < a ∧ a < b ∧ M.run w a = cell i (f 3) p t ∧
      M.run w b = cell i (f 5) q t ∧ M.output w b = M.output w s ∧
      M.space w b = M.space w s := by
  obtain ⟨left,right⟩ := visit_legs i h
  have l := left.transfer sim (by
    intro e
    exact (by decide : (0 : Fin 6) ≠ 3) (congrArg Internal.control e))
  have r := right.transfer sim (by
    intro e
    exact (by decide : (3 : Fin 6) ≠ 5) (congrArg Internal.control e))
  obtain ⟨a,sa,ea,oa,ba⟩ := l.realize (t := s) entry
  obtain ⟨b,ab,eb,ob,bb⟩ := r.realize ea
  have lower := M.head_lt w s
  rw [entry] at lower
  change q < M.space w s at lower
  have mono := M.space_mono (w := w) (show s ≤ b by omega)
  exact ⟨a,b,sa,ab,ea,eb,ob.trans oa,by omega⟩

/-- After blank-tape allocation, visit the penultimate register and
return to the last. The original interface and space budget still hold. -/
theorem ready_visit {n : Nat} {M : Transducer n 1} (h : Ready M c (r+1)) :
    Ready (M.chain visit) c (r+1) := by
  intro w
  obtain ⟨s,hs,ei,ej,et,out,bound⟩ := h w
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left M visit) rfl hs s (Nat.le_refl _)
  let input := LengthRegister.cursor w w.length (Nat.le_refl _)
  have entry : (M.chain visit).run w s =
      cell input (rightLabel n (0 : Fin 6)) (offset c (r+1) w) (bank c w (r+2)) := by
    rw [eq]
    have stopM := hs.1
    unfold Halted at stopM
    unfold relabel leftLabel
    rw [if_pos stopM,ei,ej,et]
    rfl
  have near := (bank_valid c (r+2) w).neighbours r (Nat.lt_succ_self _)
  obtain ⟨_,u,_,_,_,last,o,b⟩ :=
    visit_run input (chain_right M visit) near entry
  have halt : (M.chain visit).Halted w u := by
    unfold Halted
    rw [last]
    simp [cell,chain,rightLabel]
    exact ⟨by decide,rfl⟩
  obtain ⟨v,le,first⟩ := LengthNavigation.earliest u halt
  obtain ⟨fr,fo⟩ := (M.chain visit).frozen first.1 le
  refine ⟨v,first,?_,?_,?_,fo.symm.trans (o.trans (oe.trans out)),?_⟩
  · rw [← fr,last]; rfl
  · rw [← fr,last]; rfl
  · rw [← fr,last]; rfl
  have := (M.chain visit).space_mono (w := w) le
  omega

theorem allocated_visit (c r : Nat) :
    Ready ((build c (r+1)).chain visit) c (r+1) :=
  ready_visit (ready_bank c (r+1))


/-- Replacing one slot at its existing width preserves every other slot. -/
theorem Stores.other {bs : List Bool} (h : Stores t p bs) (q : Nat) (xs : List Bool)
    (disjoint : p+bs.length+1 < q ∨ q+xs.length+1 < p) :
    Stores (layout q xs t) p bs := by
  refine stores_of_agreement _ _ _ t ?_
  intro j lo hi
  rw [frame q xs t j (by omega)]
  exact congrFun h.symm j

theorem Valid.replace (h : Valid c r w t) (j : Fin r)
    (xs : List Bool) (len : xs.length = widthAt c w) :
    Valid c r w (layout (offset c j.val w) xs t) := by
  intro k hk
  by_cases same : k = j.val
  · subst k
    exact ⟨xs,len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl)⟩
  obtain ⟨bs,width,stored⟩ := h k hk
  refine ⟨bs,width,stored.other _ _ ?_⟩
  have mono (a b : Nat) (lt : a < b) : offset c a w + widthAt c w + 2 ≤ offset c b w := by
    rw [← stride]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  rcases Nat.lt_or_gt_of_ne same with lt | gt
  · have := mono k j.val lt
    omega
  · have := mono j.val k gt
    omega

end ATL.Complexity.RegisterMove
