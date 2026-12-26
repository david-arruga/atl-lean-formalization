import ATL.Complexity.CPreMembership

/-! The language can also be stated entirely in terms of actual
finite games. Coordinates after the declared length are immaterial.
All states other than the one in the query may have arbitrary arities. -/
namespace ATL.CPreCircuit

def GameYes (N : Nat) (w : Nat → Bool) : Prop :=
  ∃ k q p r, ∃ h : Shape N k q p, ∃ (G : FiniteCGS k q r) (s : Fin q)
    (e : ∀ a, G.moveCount s a = p) (C : Fin k → Bool) (S : Fin q → Bool),
    Matches k q p w ∧
    (∀ i < rawLength k q p, w (headLen k q p + i) =
      raw C S (table G s e (by have := h.2.2.1; omega)) i) ∧
    G.toModel.cpre (fun a => C a = true) (fun u => S u = true) s

theorem yes_game (N : Nat) (w : Nat → Bool) : Yes N w ↔ GameYes N w := by
  constructor
  · rintro ⟨k,q,p,h,tag,C,S,t,b,g⟩
    have pos : 0 < p := by have := h.2.2.1; omega
    let s : Fin q := ⟨0,h.2.1⟩
    refine ⟨k,q,p,0,h,realize h.1 pos t,s,fun _ => rfl,C,S,tag,?_,
      (realized_iff h.1 pos t s C S).mp g⟩
    rw [realize_table]
    exact b
  · rintro ⟨k,q,p,r,h,G,s,e,C,S,tag,b,g⟩
    have pos : 0 < p := by have := h.2.2.1; omega
    exact ⟨k,q,p,h,tag,C,S,table G s e pos,b,(guarantees_iff G s e pos C S).mpr g⟩

theorem game_AC0 : AC0 GameYes :=
  ⟨12,17,7,family,fun N => ⟨family_bound N,fun w => (family_iff N w).trans (yes_game N w)⟩⟩

theorem same_prefix {N : Nat} {w v : Nat → Bool} (h : ∀ i < N, w i = v i) :
    GameYes N w ↔ GameYes N v := by
  rw [← yes_game,← yes_game,← family_iff,← family_iff,Net.eval_congr (family_bound N).1 h]

/-- At each length a schedule may fix the dimensions externally, or
exclude that length. No dimension bits are then needed in the net. -/
structure Layout (N : Nat) where
  k : Nat
  q : Nat
  p : Nat
  agents : 0 < k
  states : 0 < q
  actions : 2 ≤ p
  len : rawLength k q p = N

def rawQuery {N : Nat} (l : Option (Layout N)) (w : Nat → Bool) : Prop :=
  match l with
  | none => False
  | some z => RawYes z.k z.q (by have := z.actions; omega : 0 < z.p) w

def fixed {N : Nat} (l : Option (Layout N)) : Net :=
  match l with
  | none => reject
  | some z => checked z.k z.q (by have := z.actions; omega : 0 < z.p)

theorem scheduled_AC0 (plan : ∀ N, Option (Layout N)) :
    AC0 (fun N => rawQuery (plan N)) := by
  refine ⟨8,12,4,fun N => fixed (plan N),?_⟩
  intro N
  dsimp only
  cases plan N with
  | none =>
    exact ⟨(reject_fits N).weaken (Nat.le_refl _) (by decide)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))),fun _ => by simp [fixed,rawQuery,reject_false]⟩
  | some z =>
    have pos : 0 < z.p := by have := z.actions; omega
    have a := dimension_bound z.k z.q z.p pos
    rw [z.len] at a
    exact ⟨a,raw_language pos z.k z.q⟩

end ATL.CPreCircuit
