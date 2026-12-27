import ATL.Complexity.ATSReplaySetupFeed

/-! A sufficient obligation on the suffix of each writer. Its path
starts at the prepared, correctly sized input. Each machine, alphabet,
choice of mirrors, output track and exponent is fixed before w. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack

abbrev Recipe := Word → Nat → Nat → Nat → Word

def bytes (s k j : Nat) (F : Recipe) (w : Word) : Word :=
  F w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j)

def Finishes {Q K A : Type} (P : Program Q K A) (put : Bool → A)
    (wire : K → Option Axis) (out : K) (bit : A → Bool)
    (s k j d : Nat) (F : Recipe) : Prop :=
  ∀ w : Word, ∃ y b,
    P.Path (entry P put wire w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j))
      ((w.length+2)^d) y ∧
    P.answer y.control = some b ∧ Program.project out bit y = bytes s k j F w

theorem finish_prints {Q K A : Type} (P : Program Q K A)
    (put : Bool → A) (get : A → Bool) (inv : Function.LeftInverse get put)
    (wire : K → Option Axis) (out : K) (bit : A → Bool)
    {s k j d : Nat} {F : Recipe} (h : Finishes P put wire out bit s k j d F) :
    (feed P put get wire s k j).PrintsWithin (.inr out) bit (bytes s k j F)
      (fun N => (N+2)^(max (degree s k j) d+2)) := by
  intro w
  obtain ⟨y,b,tail,ok,e⟩ := h w
  obtain ⟨i,le,r⟩ := feed_path P put get wire s k j inv w _ _ tail
  rw [Program.runFrom_initial] at r
  refine ⟨i,Nat.le_trans le (feed_bound ..),b,?_,?_⟩
  · rw [Program.observe,r]
    exact ok
  · rw [r]
    exact e

def Suffix (s k j : Nat) (F : Recipe) : Prop :=
  ∃ (Q K A : Type) (_ : Listing Q) (_ : Listing K) (_ : Listing A)
    (P : Program Q K A) (put : Bool → A) (get : A → Bool)
    (wire : K → Option Axis) (out : K) (bit : A → Bool) (d : Nat),
    Function.LeftInverse get put ∧ Finishes P put wire out bit s k j d F

theorem Suffix.printable {s k j : Nat} {F : Recipe} (h : Suffix s k j F) :
    Printable (bytes s k j F) := by
  obtain ⟨Q,K,A,lq,lk,la,P,put,get,wire,out,bit,d,inv,t⟩ := h
  exact ⟨_,_,_,inferInstance,inferInstance,la,feed P put get wire s k j,
    .inr out,bit,_,finish_prints P put get inv wire out bit t⟩

theorem Suffix.timed {s k j : Nat} {F : Recipe} (h : Suffix s k j F) :
    HardWriter.Timed (bytes s k j F) := h.printable.timed

end ATL.Complexity.ATSOracleTape.Setup
