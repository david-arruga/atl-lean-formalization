import ATL.Complexity.ATSClauseCNFSound

/-! Extend an assignment one fresh variable at a time. When the current
literal is true the next variable can be false. Otherwise it copies
the current variable. Earlier blocks retain all their assigned bits. -/
namespace ATL.Complexity.ATSClauses.CNF
variable {m b : Nat}

def Agrees (v w : Fin (Width m b) → Bool) (t : Nat) :=
  ∀ i, i.val < m+t → w i = v i

variable {u v w : Fin (Width m b) → Bool} {t s : Nat}

theorem Agrees.weaken (h : Agrees v w t) (le : s ≤ t) : Agrees v w s :=
  fun i hi => h i (by omega)

theorem Agrees.compose (h : Agrees u v t) (e : Agrees v w t) : Agrees u w t :=
  fun i hi => (e i hi).trans (h i hi)

theorem Agrees.project_eq (h : Agrees v w t) : project w = project v := by
  funext i
  exact h (input b i) (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..))

theorem Agrees.read (h : Agrees v w t) (lt : s < t) (hs : s ≤ b) :
    w (aux m b s) = v (aux m b s) :=
  h _ (by rw [aux_val m hs]; omega)

def write (w : Fin (Width m b) → Bool) (t : Nat) (d : Bool) :=
  fun i => if i = aux m b t then d else w i

theorem written (d : Bool) : write w t d (aux m b t) = d := if_pos rfl

theorem preserved (d : Bool) (bound : t ≤ b) : Agrees w (write w t d) t := by
  intro i hi
  have e : i ≠ aux m b t := by
    rintro rfl
    rw [aux_val m bound] at hi
    omega
  exact if_neg e

theorem keep_chain (c : List (Lit m)) (bound : t + c.length < b)
    (h : Agrees v w (t + c.length + 1)) (ok : All v (chain b t c)) :
    All w (chain b t c) := by
  induction c generalizing t with
  | nil =>
    simp only [chain,all_cons,wins_unit] at ok ⊢
    exact ⟨(h.read (by simp) (by simp at bound; omega)).trans ok.1,by simp [All]⟩
  | cons l c ih =>
    rw [chain,all_cons,wins_link] at ok ⊢
    rw [List.length_cons] at h bound
    refine ⟨?_,ih (by omega) (by rw [show t+1+c.length+1 = t+(c.length+1)+1 by omega]; exact h) ok.2⟩
    rw [h.read (s:=t) (by omega) (by omega),h.project_eq,
      h.read (s:=t+1) (by omega) (by omega)]
    exact ok.1

theorem fill_chain (v : Fin (Width m b) → Bool) (t : Nat) (c : List (Lit m))
    (bound : t + c.length < b)
    (live : v (aux m b t) = true → Hits (project v) c) :
    ∃ w, Agrees v w (t+1) ∧ All w (chain b t c) := by
  induction c generalizing t v with
  | nil =>
    refine ⟨v,fun _ _ => rfl,?_⟩
    rw [chain,all_cons,wins_unit]
    refine ⟨?_,by simp [All]⟩
    cases e : v (aux m b t)
    · rfl
    · have h := live e
      simp [Hits] at h
  | cons l c ih =>
    rw [List.length_cons] at bound
    let d := if project v l.1 = l.2 then false else v (aux m b t)
    let u := write v (t+1) d
    have old : Agrees v u (t+1) := preserved _ (by omega)
    have step : u (aux m b (t+1)) = true → Hits (project u) c := by
      rw [old.project_eq]
      change write v (t+1) d (aux m b (t+1)) = true → _
      rw [written]
      unfold d
      split
      · simp
      · intro on
        exact ((hits_cons ..).mp (live on)).resolve_left (by assumption)
    obtain ⟨w,agree,ok⟩ := ih u (t+1) (by omega) step
    have same := old.compose (agree.weaken (by omega))
    refine ⟨w,same,?_⟩
    rw [chain,all_cons,wins_link]
    refine ⟨?_,ok⟩
    rw [same.read (s:=t) (by omega) (by omega),same.project_eq,
      agree.read (s:=t+1) (by omega) (by omega)]
    intro on
    by_cases h : project v l.1 = l.2
    · exact .inl h
    · exact .inr ((written d).trans (by simp [d,h,on]))

end ATL.Complexity.ATSClauses.CNF
