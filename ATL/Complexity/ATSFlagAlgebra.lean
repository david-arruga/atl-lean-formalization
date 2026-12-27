import ATL.Complexity.ATSFlagReverse

/-! Composition rules for word producers. The length of either operand
is bounded by the cost of the previously constructed machines. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex
variable {s k j : Nat} {u v z : Word → Word} {Q K : Type}

abbrev Writes (s k j : Nat) (u : Word → Word) := Generates s k j (single u)
abbrev Counts (s k j : Nat) (f : Word → Nat) := Writes s k j (fun w => unary (f w))

theorem binary [Listing Q] [Listing K] (h : Writes s k j u) (g : Writes s k j v)
    (P : Program Q K Bool) (link : K → Option (Unit ⊕ Unit)) (out : K) (c r : Nat)
    (step : ∀ w, ∃ y, P.Path (P.enter link (Sum.elim (single u w) (single v w)))
        (c*(max (u w).length (v w).length+1)^r) y ∧
        P.answer y.control = some true ∧ y.stacks out = z w) :
    Writes s k j z := by
  obtain ⟨d,l⟩ := (h.pair g).length
  apply (h.pair g).bind (e:=c.log2+1+(d+1)*r) P link (fun _ => some out)
  intro w
  obtain ⟨y,a,yes,f⟩ := step w
  have b : max (u w).length (v w).length ≤ (w.length+2)^d :=
    Nat.max_le.mpr ⟨l w (.inl ()),l w (.inr ())⟩
  exact ⟨y,a.mono (grow b c r),yes,funext (fun _ => f)⟩

def joinWire (b : Bool) : Option (Unit ⊕ Unit) :=
  if b then some (.inr ()) else some (.inl ())

theorem append (h : Writes s k j u) (g : Writes s k j v) :
    Writes s k j (fun w => u w ++ v w) := by
  apply binary h.reverse g turn joinWire true 1 1
  intro w
  have a : turn.enter joinWire (Sum.elim (single (fun w => (u w).reverse) w) (single v w)) =
      reverseState false (u w).reverse (v w) := by
    unfold Program.enter reverseState
    congr 1
    funext b
    cases b <;> rfl
  rw [a,Nat.one_mul,Nat.pow_one]
  refine ⟨_,(turnPath _ _).mono (by omega),rfl,?_⟩
  change (u w).reverse.reverse ++ v w = _
  rw [List.reverse_reverse]

def bitProgram (b : Bool) : Program Bool Unit Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ _ := (true,fun _ => .push b)

theorem letter (s k j : Nat) (b : Bool) : Writes s k j (fun _ => [b]) := by
  apply (setup s k j).bind (e:=0) (bitProgram b) (fun _ => none) some
  intro w
  rw [Nat.pow_zero]
  exact ⟨_,.step rfl,rfl,rfl⟩

theorem fixed (s k j : Nat) (xs : Word) : Writes s k j (fun _ => xs) := by
  induction xs with
  | nil => exact (setup s k j).route (fun _ => none)
  | cons b xs ih => exact append (letter s k j b) ih

theorem constant (s k j c : Nat) : Counts s k j (fun _ => c) :=
  fixed s k j (unary c)

theorem plus {f g : Word → Nat} (a : Counts s k j f) (b : Counts s k j g) :
    Counts s k j (fun w => f w + g w) := by
  simpa only [Counts,unary,List.replicate_append_replicate] using append a b

end ATL.Complexity.ATSRetained
