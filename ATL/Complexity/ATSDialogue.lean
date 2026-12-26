import ATL.Complexity.ATSSequentialFamily

/-! MC-011. An abstract adaptive controller can be compiled
without unrolling its tree of hypothetical answers. A terminal
state repeats its decision. Only queries count towards the
round limit. The next module specifies the separate uniformity
requirement on replaying a supplied prefix with a verifier. -/
namespace ATL.Complexity.ATSDialogue
open Encoding

inductive Request (S : Type) where
  | halt (bit : Bool)
  | ask (query : Word) (resume : Bool → S)

structure Controller (S : Type) where
  start : Word → S
  poll : S → Request S

variable {S : Type} (C : Controller S) (O : Word → Bool)

def respond (u : S) : Bool :=
  match C.poll u with
  | .halt b => b
  | .ask q _ => O q

def advance (u : S) (b : Bool) : S :=
  match C.poll u with
  | .halt _ => u
  | .ask _ f => f b

def run (w : Word) : Nat → S
  | 0 => C.start w
  | i+1 =>
    let u := run w i
    advance C u (respond C O u)

/-- This operation makes no oracle calls. A prefix of length i
identifies the next request or an already terminal state. -/
def replay {p : Nat} (w : Word) (a : Fin p → Bool) : Nat → S
  | 0 => C.start w
  | i+1 => advance C (replay w a i) (if h : i < p then a ⟨i,h⟩ else false)

def stream (w : Word) (p : Nat) (i : Fin p) := respond C O (run C O w i.val)

theorem replay_eq (w : Word) (p i : Nat) (h : i ≤ p) :
    replay C w (stream C O w p) i = run C O w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [replay,ih (by omega),dif_pos (by omega)]
    rfl

theorem causal {w : Word} {p i : Nat} {a b : Fin p → Bool}
    (h : ∀ t, t.val < i → a t = b t) :
    replay C w a i = replay C w b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [replay,replay,ih (fun t l => h t (by omega))]
    split
    · rename_i hi
      rw [h ⟨i,hi⟩ (by simp)]
    · rfl

theorem terminal {w : Word} {b : Bool} {i j : Nat}
    (e : C.poll (run C O w i) = .halt b) (le : i ≤ j) :
    run C O w j = run C O w i := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [run,ih,advance,e]

theorem final {w : Word} {p i : Nat} {b : Bool} (pos : 0 < p) (h : i < p)
    (e : C.poll (run C O w i) = .halt b) :
    stream C O w p ⟨p-1,by omega⟩ = b := by
  change respond C O (run C O w (p-1)) = _
  rw [terminal C O e (by omega),respond,e]

end ATL.Complexity.ATSDialogue
