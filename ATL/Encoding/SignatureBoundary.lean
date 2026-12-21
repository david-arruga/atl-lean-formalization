import ATL.Encoding.SignatureModels
import ATL.Complexity.Transducer

namespace ATL.Encoding.Listed.Signature

open Forward.Bare
variable {p : Block.Positive}

/-- One fixed interpretation of binary outputs for a given signature.
Invalid codes may be given any default model and point. -/
structure Decoder (p : Block.Positive) where
  State : Word → Type
  model : (w : Word) → Model (Fin 1) (State w) (Fin p.val)
  point : ∀ w, State w

/-- We only need the decoded point to be covered. Both pointed
bisimulation and coverage of the entire target suffice. -/
def Covers {S : Type} (M : Model (Fin 1) S (Fin p.val)) (D : Decoder p) (w : Word) :=
  ∃ R, M.AlternatingBisimulation (D.model w) R ∧ ∃ s, R s (D.point w)

theorem label_bound (D : Decoder p) :
    ∃ v : Vector Bool p.val, ∀ w, (∀ i : Fin p.val,
      v[i.val] = true ↔ (D.model w).label (D.point w) i) → p.val ≤ w.length := by
  classical
  obtain ⟨v,h⟩ := missing p.val (fun w => Vector.ofFn fun i =>
    decide ((D.model w).label (D.point w) i))
  refine ⟨v,fun w hw => h w ?_⟩
  apply Vector.ext
  intro i hi
  simp [← hw]

variable (q : Block.Positive)

def faithful (v : Vector Bool p.val) (D : Decoder p) (w : Word) :=
  Covers (attach (game q p v)).game.toModel D w ∨
  Covers ((listed q p v).system (legal q p v)).toModel D w

theorem output_bound (D : Decoder p) :
    ∃ v : Vector Bool p.val, ∀ w, faithful q v D w → p.val ≤ w.length := by
  obtain ⟨v,h⟩ := label_bound D
  refine ⟨v,fun w hw => h w ?_⟩
  rcases hw with ⟨R,b,s,hs⟩ | ⟨R,b,s,hs⟩ <;> exact b.atoms hs

def width (f : Nat → Nat) (q : Block.Positive) : Block.Positive :=
  ⟨f (2*q.val)+1,Nat.succ_pos _⟩

/-- At every even positive structural size. The decoder may be chosen
after the bound and the size, but before the common label. -/
theorem beyond (f : Nat → Nat) (D : Decoder (width f q)) :
    let a := width f q
    ∃ v : Vector Bool a.val,
      q.val + (attach (game q a v)).game.transitionCount = 2*q.val ∧
      (listed q a v).Valid ∧ Sets.Reduced (listed q a v) ∧
      Sets.size (listed q a v) = 2*q.val ∧
      ∀ w, faithful q v D w → f (2*q.val) < w.length := by
  intro a
  obtain ⟨v,h⟩ := output_bound q D
  exact ⟨v,game_size q a v,legal q a v,reduced q a v,set_size q a v,h⟩

theorem ticks (f : Nat → Nat) (D : Decoder (width f q)) :
    ∃ v : Vector Bool (width f q).val,
      ∀ {n a} (T : Complexity.Transducer n a) (input : Word) (t : Nat),
        faithful q v D (T.output input t) → f (2*q.val) < t := by
  obtain ⟨v,_,_,_,_,h⟩ := beyond q f D
  exact ⟨v,fun T w t ok => Nat.lt_of_lt_of_le (h _ ok) (T.output_length w t)⟩

end ATL.Encoding.Listed.Signature
