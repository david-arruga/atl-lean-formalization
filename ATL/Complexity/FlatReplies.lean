import ATL.Complexity.FlatChannels

/-! Every real profile has an accepted record. Proper challenges are steered by outside agents. A full coalition has no outside agent. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

def arena (n : Nat) (w : Word) :=
  MoveTable.game n (base w+base w) (by unfold base; omega)

def ready (σ : Fin k → Fin n) (f : Tree k p) (x : Word) (Z : Profile n (tree f) → Word) :=
  ∀ j, ∃ y, speaks σ f j y ∧ accept k p (tree f) x y (Z j)

theorem readyAt (r : ready σ f x Z) {u : Word} (a : u ∈ windows f []) (m : modal u)
    (j : Profile n (tree f)) :
    ∃ y, speaks σ f j y ∧
      (value p x u → elect k y u → value p (Z j) (body k u)) ∧
      (¬ value p x u → grand k p (tree f) u ∨ challenge k (tree f) y u →
        ¬ value p (Z j) (body k u)) := by
  obtain ⟨y,h,t⟩ := r j
  exact ⟨y,h,(allWindows _ f []).mp t.2.2.2.2.2 u a m⟩

theorem rejectMove (h : f.decode.Faithful σ) (r : ready σ f x Z)
    {u : Word} (a : u ∈ windows f []) (m : modal u) (neg : ¬value p x u)
    (move : (arena n (tree f)).CoalitionMove (owner σ u) none) :
    ∃ j : Profile n (tree f), (arena n (tree f)).Compatible (owner σ u) none move j ∧
      ¬value p (Z j) (body k u) := by
  classical
  by_cases g : grand k p (tree f) u
  · obtain ⟨j,l⟩ := (arena n (tree f)).exists_completion (owner σ u) none move
    obtain ⟨_,_,_,v⟩ := readyAt r a m j
    exact ⟨j,l,v neg (.inl g)⟩
  have outside : ∃ b, ¬owner σ u b := by
    apply Classical.byContradiction
    intro d
    apply g
    intro i b
    apply (member_owner h a m ((named_eq ..).mp b)).mp
    exact Classical.byContradiction fun t => d ⟨_,t⟩
  let B := base (tree f)
  obtain ⟨j,l,v,e⟩ := MoveTable.reply (m:=B) (l:=B) (Nat.le_refl (B+B))
    (owner σ u) outside ⟨u.length,low a⟩ move
  obtain ⟨y,d,_,z⟩ := readyAt r a m j
  refine ⟨j,l,z neg (.inr ⟨d.1.trans e,?_⟩)⟩
  intro i t
  by_cases b : f.decode.support i
  · apply (member_owner h a m b).mp
    rw [d.2.1 i b] at t
    exact Classical.byContradiction fun q => (Nat.not_le.mpr t) (v (σ i) q).1
  · rw [d.2.2 i b] at t
    exact (Nat.lt_irrefl _ t).elim

end ATL.Complexity.FlatSAT
