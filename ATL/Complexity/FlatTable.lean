import ATL.Complexity.FlatReplies

/-! A single move table realizes all requested predecessor bits, with independent successor labels per joint action. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

def table (n : Nat) (f : Tree k p) (x : Word) (Z : Profile n (tree f) → Word) :
    Model (Fin n) (Option (Profile n (tree f))) (Fin p) where
  toGame := arena n (tree f)
  label s i := ATSCell.bit (s.elim x Z) i.val = true

theorem tableStep (h : f.decode.Faithful σ) (r : ready σ f x Z) {u : Word}
    (a : u ∈ windows f []) (m : modal u) (T : Option (Profile n (tree f)) → Prop)
    (truth : ∀ j, value p (Z j) (body k u) ↔ T (some j)) :
    value p x u ↔ (table n f x Z).cpre (owner σ u) T none := by
  constructor
  · intro l
    have d := low a
    let i : Fin (base (tree f)+base (tree f)) := ⟨u.length,by omega⟩
    refine ⟨fun _ _ => i,fun j c => (truth j).mp ?_⟩
    obtain ⟨y,b,q,_⟩ := readyAt r a m j
    apply q l
    intro t g
    rw [b.2.1 t (included a m g)]
    exact congrArg Fin.val (c (σ t) ⟨t,g,rfl⟩ : j (σ t) = i)
  · rintro ⟨move,v⟩
    apply Classical.byContradiction
    intro b
    obtain ⟨j,c,z⟩ := rejectMove h r a m b move
    exact z ((truth j).mpr (v j c))

end ATL.Complexity.FlatSAT
