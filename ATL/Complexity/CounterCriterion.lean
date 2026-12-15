import ATL.Complexity.CounterRegions
import ATL.Complexity.CounterPairs
import ATL.Complexity.StrategicCases

/-! Sufficient physical replacements phrased entirely in terms of
vectors, the encoded word, and the two-counter algorithm. -/
namespace ATL.Complexity.CounterCriterion
open Encoding RegionPass IndexedAtom StrategicCases CounterRegions Instructions DecisionLink

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Bits" => Vector Bool Q
local notation "Mask" => Vector Bool x.players.val
local notation "Stack" => List (Report Q)
local notation "L" => x.formula.decode.nodeCount
local notation "W" => encodeGame x

def putBack (body : IndexedSwitch.Body) (b : Nat) (i : Nat) (st tail : Stack) (v : Bits) :=
  ∃ t ≤ b, Call body.tm i (layoutAt x st) t true i (layoutAt x (⟨v,0,0⟩ :: tail))

def Site (i : Nat) (o : Op x.players.val x.atoms.val) :=
  i ∈ ProgramIndex.startsAt x ∧ ∃ w, (encodeGame x).drop i = put o w

structure Replacements (d : Bodies) (b : Nat) : Prop where
  next : ∀ i (c : Mask), Site x i (.next c) → ∀ r st, st.length+1 < L →
    putBack x d.next b i (r :: st) st (pass x W c r.bits (fun _ z => z))
  always : ∀ i (c : Mask), Site x i (.always c) → ∀ r st, st.length+1 < L →
    putBack x d.always b i (r :: st) st (safe x W c r.bits Q)
  reach : ∀ i (c : Mask), Site x i (.until c) → ∀ r t st, st.length+2 < L →
    putBack x d.reach b i (r :: t :: st) st (untilBits x W c r.bits t.bits Q)

variable {x} {d : Bodies} {b : Nat}

theorem next (h : Replacements x d b) (c : Mask) : Handles x d.next.tm (.next c) b := by
  intro i m w e st out l p
  cases st with
  | nil => contradiction
  | cons r st =>
    cases p
    have a := h.next i c ⟨m,w,e⟩ r st l
    unfold putBack at a
    rw [stack x _ _ _ (exactNext x (by simp) c r)] at a
    exact a

theorem always (h : Replacements x d b) (c : Mask) : Handles x d.always.tm (.always c) b := by
  intro i m w e st out l p
  cases st with
  | nil => contradiction
  | cons r st =>
    cases p
    have a := h.always i c ⟨m,w,e⟩ r st l
    unfold putBack at a
    rw [stack x _ _ _ (exactSafe x (by simp) c r Q)] at a
    exact a

theorem reach (h : Replacements x d b) (c : Mask) : Handles x d.reach.tm (.until c) b := by
  intro i m w e st out l p
  cases st with
  | nil => contradiction
  | cons r st =>
    cases st with
    | nil => contradiction
    | cons t st =>
      cases p
      have a := h.reach i c ⟨m,w,e⟩ r t st l
      unfold putBack at a
      rw [stack x _ _ _ (exactUntil x (by simp) c r t Q)] at a
      exact a

theorem sufficient (c e : Nat) (h : ∀ x, Replacements x d (c*((encodeGame x).length+2)^e)) :
    InP CanonicalDecision.target :=
  StrategicCases.sufficient (d := d) c e fun x => ⟨next (h x),always (h x),reach (h x)⟩

end ATL.Complexity.CounterCriterion
