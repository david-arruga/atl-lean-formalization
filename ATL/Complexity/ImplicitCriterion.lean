import ATL.Complexity.ImplicitPadding

/-! No decoding promise. A failed parse or a formula of the wrong
shape fails the check for every pair. A valid query determines
its coalition and target uniquely before either block is read. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding Guarded

def check (x : Wire.Query) (z v : Word) :=
  ∃ c a, x.formula = .next c (.atom a) ∧
    (matrix (x.rows x.start) (fun i => c[i.val]) (fun t => (x.rows t).labels[a.val]) z v).out = true

def accepts (w z v : Word) := ∃ x, Wire.decode w = some x ∧ check x z v

def decision (w : Word) :=
  ∃ z : Word, z.length = w.length+2 ∧ ∀ v : Word, v.length = w.length+2 → accepts w z v

theorem iff_pre (w : Word) : decision w ↔ Wire.Pre w := by
  constructor
  · rintro ⟨z,l,h⟩
    obtain ⟨x,d,c,a,e,_⟩ := h z l
    refine ⟨x,d,c,a,e,?_⟩
    let mask := fun i : Fin x.players.val => c[i.val]
    let goal := fun t => (x.rows t).labels[a.val]
    apply (predecessor x.toInput x.start mask goal).mp
    refine ⟨profile _ z,fun j => ?_⟩
    have g : Listed.choices (x.rows x.start).menus ≤ w.length+2 := by
      rw [(Wire.decode_iff ..).mp d]
      exact fits x
    obtain ⟨v,u,r⟩ := padded j g
    obtain ⟨y,d',b,t,f,q⟩ := h v u
    rw [d] at d'
    cases d'
    rw [e] at f
    cases f
    rw [result,r] at q
    exact q
  · rintro ⟨x,d,c,a,e,h⟩
    let mask := fun i : Fin x.players.val => c[i.val]
    let goal := fun t => (x.rows t).labels[a.val]
    obtain ⟨j,r⟩ := (predecessor x.toInput x.start mask goal).mpr h
    have g : Listed.choices (x.rows x.start).menus ≤ w.length+2 := by
      rw [(Wire.decode_iff ..).mp d]
      exact fits x
    obtain ⟨z,l,u⟩ := padded j g
    refine ⟨z,l,fun v _ => ⟨x,d,c,a,e,?_⟩⟩
    rw [result,u]
    exact r _

end ATL.Complexity.Implicit.Upper
