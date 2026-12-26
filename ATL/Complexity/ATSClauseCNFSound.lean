import ATL.Complexity.ATSClauseCNFChain

/-! Project any winning assignment of the three-literal instance onto
the original variables. A forced chain cannot continue through its
negative final unit. Consequently every input clause has a true literal. -/
namespace ATL.Complexity.ATSClauses.CNF
variable {m b : Nat}

def Hits (v : Fin m → Bool) (c : List (Lit m)) := ∃ l ∈ c, v l.1 = l.2

def Wins (v : Fin m → Bool) (c : Clause m) := ∃ i, v (c i).1 = (c i).2

def All (v : Fin m → Bool) (cs : List (Clause m)) := ∀ c ∈ cs, Wins v c

theorem hits_cons (v : Fin m → Bool) (l : Lit m) (c : List (Lit m)) :
    Hits v (l::c) ↔ v l.1 = l.2 ∨ Hits v c := by simp [Hits]

theorem all_cons (v : Fin m → Bool) (l : Clause m) (c : List (Clause m)) :
    All v (l::c) ↔ Wins v l ∧ All v c := by simp [All]

theorem all_append (v : Fin m → Bool) (c d : List (Clause m)) :
    All v (c ++ d) ↔ All v c ∧ All v d := by simp [All,or_imp,forall_and]

theorem wins_triple (v : Fin m → Bool) (x y z : Lit m) :
    Wins v (triple x y z) ↔ v x.1 = x.2 ∨ v y.1 = y.2 ∨ v z.1 = z.2 := by
  constructor
  · rintro ⟨i,h⟩
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem wins_unit (v : Fin m → Bool) (i : Fin m) (d : Bool) :
    Wins v (unit i d) ↔ v i = d :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

def project (w : Fin (Width m b) → Bool) : Fin m → Bool := fun i => w (input b i)

theorem wins_taut (w : Fin (Width m b) → Bool) : Wins w (taut m b) := by
  rw [taut,wins_triple]
  cases w (aux m b b)
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem wins_link (w : Fin (Width m b) → Bool) (t : Nat) (l : Lit m) :
    Wins w (link b t l) ↔
      (w (aux m b t) = true → project w l.1 = l.2 ∨ w (aux m b (t+1)) = true) := by
  rw [link,wins_triple]
  change w (aux m b t) = false ∨ project w l.1 = l.2 ∨ w (aux m b (t+1)) = true ↔ _
  cases w (aux m b t) <;> simp

theorem chain_hit (w : Fin (Width m b) → Bool) (t : Nat) (c : List (Lit m))
    (ok : All w (chain b t c)) (on : w (aux m b t) = true) :
    Hits (project w) c := by
  induction c generalizing t with
  | nil =>
    have off := (wins_unit ..).mp (ok _ (.head _))
    exact Bool.noConfusion (on.symm.trans off)
  | cons l c ih =>
    rw [chain,all_cons,wins_link] at ok
    rw [hits_cons]
    exact (ok.1 on).imp_right (ih _ ok.2)

theorem rows_hold (w : Fin (Width m b) → Bool) (t : Nat) (f : Form m)
    (ok : All w (rows b t f)) : Holds f (project w) := by
  induction f generalizing t with
  | nil => simp [Holds]
  | cons c f ih =>
    rw [rows,all_cons,wins_unit,all_append] at ok
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact chain_hit w _ _ ok.2.1 ok.1
    · exact ih _ ok.2.2 d h

/-- The array index in the target refers to exactly one emitted row. -/
theorem translated (f : Form m) :
    Satisfiable (translate f) ↔ ∃ w, All w (rows (volume f) 0 f) := by
  unfold Satisfiable
  apply exists_congr
  intro w
  constructor
  · intro h c hc
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    subst c
    let j : Fin (count f) := ⟨i.val,Nat.lt_of_lt_of_eq i.isLt (rows_length ..)⟩
    have u : Wins w ((translate f).clause j) := h j
    simp only [translate,List.getElem_toArray,j] at u
    exact u
  · intro h j
    change Wins w ((translate f).clause j)
    simp only [translate,List.getElem_toArray]
    exact h _ (List.getElem_mem _)

theorem sound (f : Form m) (h : Satisfiable (translate f)) : Sat f := by
  obtain ⟨w,ok⟩ := (translated f).mp h
  exact ⟨project w,rows_hold w 0 f ok⟩

end ATL.Complexity.ATSClauses.CNF
