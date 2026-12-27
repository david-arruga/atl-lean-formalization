import ATL.Complexity.ATSCheckedDecode

/-! Discharge the physical polynomial clock for a computation on
the actual word. A restricted family obtains agreement on that
family alone. The syntax application ranges over every word. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSStack ATSRetained.Family

def rawWords {X : Type} (w : X → Word) : Context X where
  size x := (w x).length
  Port := Unit
  data x _ := w x
  bound := ⟨1,by intro x i; simp⟩

theorem onWords {X : Type} (w : X → Word) {p : X → Prop} (h : Test (rawWords w) p) :
    ∃ V : Language, InP V ∧ ∀ x, V (w x) ↔ p x := by
  obtain ⟨b,⟨Q,K,lq,lk,P,wire,out,d,g⟩,s⟩ := h
  let R := P.join finish (fun _ => true) out
  let links := Program.mirror out (none : Option Unit) wire
  refine ⟨language R links (d+2),polynomial R links (d+2),fun x => ?_⟩
  obtain ⟨y,a,yes,eq⟩ := g x
  obtain ⟨t,path,ok⟩ := readBit P out (b:=b x) a yes eq
  refine (agree R links (d+2) _ _ ?_ ok).trans (s x)
  unfold R links
  erw [Program.enter_before P wire _ finish (fun _ => true) out _ rfl]
  apply path.mono
  change ((w x).length+2)^d+1+1 ≤ _
  have g := Nat.one_le_pow d ((w x).length+2) (by omega)
  have f := Nat.mul_le_mul_left (((w x).length+2)^d)
    (Nat.pow_le_pow_left (show 2 ≤ (w x).length+2 by omega) 2)
  rw [Nat.pow_add]
  omega

theorem decideWords {p : Language} (h : Test (rawWords id) p) : InP p := by
  obtain ⟨V,d,e⟩ := onWords id h
  have g : V = p := funext (fun x => propext (e x))
  exact g ▸ d

def Parsed (w : Word) := (Listed.Wire.decode w).isSome = true

theorem syntaxInP : InP Parsed :=
  decideWords (Test.bit (Checked.parsedBit (input (rawWords id) (some ()))))

end ATL.Complexity.ATSPromise
