import ATL.Encoding.ArrivalGateSuccess
import ATL.Complexity.WordValidator

/-! Complete word interface on the existing restoring validator. A failed
query can be a valid instance. Rejection means malformed encoding only. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity

def budget (N : Nat) :=
  WordValidator.time N + 282*N^3+142*N^2+153*N+79

def Produces {n a : Nat} (M : Machine n a) (w : Word) (j : Nat) (r : Option Word) :=
  First M w j r.isSome ∧
  ∀ v, r = some v → (run M j (start M w)).back.work.input = Physical.place v

theorem complete (w : Word) :
    ∃ j ≤ budget w.length, Produces WordValidator.machine w j (Shared.write w) := by
  obtain ⟨t,le,h,back⟩ := WordValidator.complete w
  rw [GameScan.agrees] at h back
  unfold Shared.write
  cases e : decodeGame w with
  | none =>
    rw [e] at h
    exact ⟨t+1,by unfold budget; omega,rejected _ h,by simp⟩
  | some x =>
    rw [e] at h back
    have eq := (decodeGame_iff ..).mp e
    subst w
    have g := accepted _ x h (back rfl)
    have f := (Engine.physical x).2.2
    refine ⟨delay (encodeGame x) t+2*Engine.time x,?_,g.1,?_⟩
    · unfold delay budget
      omega
    · intro v hv
      cases Option.some.inj hv
      exact g.2

theorem sextic (N : Nat) : budget N ≤ 767*(N+5)^6 := by
  have a : N ≤ (N+5)^6 := Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_self_pow (by decide) _)
  have f (i : Nat) (h : i ≤ 6) : N^i ≤ (N+5)^6 :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_right ..) i) (Nat.pow_le_pow_right (by omega) h)
  have := f 3 (by decide)
  have := f 2 (by decide)
  have := f 0 (by decide)
  rw [Nat.pow_zero] at this
  unfold budget WordValidator.time
  omega

end ATL.Encoding.Listed.Forward.Gate
