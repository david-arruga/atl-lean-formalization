import ATL.Complexity.FlatResponders

/-! Profiles with an accepted certificate realize precisely the desired strategic bits. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem enforce (d : 2 ≤ N) (h : f.decode.Faithful σ) (r : ready R N σ f x Z) {u : Word}
    (a : u ∈ windows f []) (m : maskTag u) (W : (Nat → Node n (tree f) N) → Prop)
    (truth : ∀ j, inspect R k p N (Z j) u ↔ W (route d j)) :
    value p x u ↔ (chain d n f x Z).Enforces (owner σ u) none W := by
  rw [force d]
  constructor
  · intro l
    have lowVote := low a
    let i : Fin (base (tree f)+base (tree f)) := ⟨u.length,by omega⟩
    refine ⟨fun _ _ => i,fun j c => (truth j).mp ?_⟩
    obtain ⟨y,b,q,_⟩ := readyAt R r a m j
    apply q l
    intro t g
    rw [b.2.1 t (included a m g)]
    exact congrArg Fin.val (c (σ t) ⟨t,g,rfl⟩ : j (σ t) = i)
  · rintro ⟨move,v⟩
    apply Classical.byContradiction
    intro b
    obtain ⟨j,c,z⟩ := rejectMove R h r a m b move
    exact z ((truth j).mpr (v j c))

end ATL.Complexity.FlatSAT.Temporal
