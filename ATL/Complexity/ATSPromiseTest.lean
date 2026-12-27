import ATL.Complexity.ATSPromiseMenu

/-! Bounded quantification by enumeration of markers. Quantifiers
may use the computed dimensions of the current menu or proposal. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSRetained.Family

def Test {X : Type} (C : Context X) (p : X → Prop) :=
  ∃ b, Bit C b ∧ ∀ x, b x = true ↔ p x

namespace Test
variable {X : Type} {C : Context X} {p q : X → Prop} {n : X → Nat}

theorem bit {b : X → Bool} (h : Bit C b) : Test C (fun x => b x = true) :=
  ⟨_,h,fun _ => Iff.rfl⟩

theorem iff (h : Test C p) (e : ∀ x, p x ↔ q x) : Test C q := by
  obtain ⟨b,a,g⟩ := h
  exact ⟨_,a,fun x => (g x).trans (e x)⟩

theorem toBit {b : X → Bool} (h : Test C (fun x => b x = true)) : Bit C b := by
  obtain ⟨f,a,g⟩ := h
  rwa [show b = f from funext (fun x => Bool.eq_iff_iff.mpr (g x).symm)]

theorem neg (h : Test C p) : Test C (fun x => ¬ p x) := by
  obtain ⟨b,a,g⟩ := h
  exact ⟨_,mux a (letter C false) (letter C true),fun x => by simp [← g]⟩

theorem both (h : Test C p) (v : Test C q) : Test C (fun x => p x ∧ q x) := by
  obtain ⟨b,a,g⟩ := h
  obtain ⟨c,d,t⟩ := v
  exact ⟨_,gate (· && ·) a d,fun x => by simp [g,t]⟩

theorem implies (h : Test C p) (v : Test C q) : Test C (fun x => p x → q x) :=
  (h.both v.neg).neg.iff (by intro x; simp)

def marker (b : Bool) : Word := if b then [true] else []

theorem marked {A : Type} (xs : List A) (b : A → Bool) :
    (xs.flatMap fun i => marker (b i)).head?.isSome = true ↔ ∃ i ∈ xs, b i = true := by
  induction xs with
  | nil => simp
  | cons i xs ih => cases h : b i <;> simp [h,marker] at * <;> exact ih

theorem someIndex (a : Num C n) {f : (x : X) → Fin (n x) → Prop}
    (h : Test (extend a) (fun u => f u.1 u.2)) : Test C (fun x => ∃ i, f x i) := by
  obtain ⟨b,d,g⟩ := h
  have t := enumerate a (f:=fun x i => marker (b ⟨x,i⟩))
    (branch d (fixed _ [true]) (fixed _ []))
  refine ⟨_,lookup t (constant C 0) Option.isSome,fun x => ?_⟩
  rw [← List.head?_eq_getElem?,marked _ (fun i => b ⟨x,i⟩)]
  simp [g]

theorem all (a : Num C n) {f : (x : X) → Fin (n x) → Prop}
    (h : Test (extend a) (fun u => f u.1 u.2)) : Test C (fun x => ∀ i, f x i) :=
  (someIndex a (f:=fun x i => ¬f x i) h.neg).neg.iff (by intro x; simp)

end Test
end ATL.Complexity.ATSPromise
