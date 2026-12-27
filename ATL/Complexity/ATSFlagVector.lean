import ATL.Complexity.ATSFlagTable

/-! Array access with dimensions depending on the input. The tracks
contain only the encoded words, with no runtime type information. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSStack Access
variable {X : Type} {A : X → Type} {C : Context X}
  {code : (x : X) → A x → Word} {xs : (x : X) → List (A x)}

abbrev VectorOf (C : Context X) {A : X → Type} (code : (x : X) → A x → Word)
    (xs : (x : X) → List (A x)) :=
  Emit C (fun x => sequence (code x) (xs x))

theorem VectorOf.length (a : VectorOf C code xs) : Num C (fun x => (xs x).length) := by
  apply (a.pair (constant C 0)).pass (machine true) Access.wire .out 1 1
  intro x l fit
  dsimp only
  rw [entry,Nat.one_mul,Nat.pow_one]
  have p := count (code x) (xs x) 0
  rw [Nat.zero_add] at p
  exact ⟨_,p.mono (Nat.succ_le_succ (fit (.inl ()))),rfl,rfl⟩

theorem VectorOf.get {i : X → Nat} (a : VectorOf C code xs) (b : Num C i)
    (lt : ∀ x, i x < (xs x).length) : Emit C (fun x => code x ((xs x).get ⟨i x,lt x⟩)) := by
  suffices Emit C (fun x => (code x ((xs x).get ⟨i x,lt x⟩)).reverse) by
    simpa only [List.reverse_reverse] using reverse this
  apply (a.pair b).pass (machine false) Access.wire .out 1 1
  intro x l fit
  dsimp only
  rw [entry,Nat.one_mul,Nat.pow_one]
  obtain ⟨s,p⟩ := Access.find (code x) (xs x) (i x) (lt x)
  exact ⟨_,p.mono (Nat.le.step (fit (.inl ()))),rfl,rfl⟩

theorem VectorOf.up {n : X → Nat} (a : VectorOf C code xs) (h : Num C n) :
    VectorOf (extend h) (A:=fun t => A t.1) (fun t => code t.1) (fun t => xs t.1) :=
  lift h a

theorem VectorOf.current (a : VectorOf C code xs) :
    Emit (extend a.length) (fun t => code t.1 ((xs t.1).get t.2)) :=
  (a.up a.length).get (index a.length) (fun t => t.2.isLt)

theorem VectorOf.each (h : VectorOf C code xs) {f : (x : X) → A x → Word}
    (a : Emit (extend h.length) (fun t => f t.1 ((xs t.1).get t.2))) :
    Emit C (fun x => (xs x).flatMap (f x)) := by
  simp only [list_eq (xs _) (f _)]
  exact enumerate h.length (f:=fun x i => f x ((xs x).get i)) a

end ATL.Complexity.ATSRetained.Family
