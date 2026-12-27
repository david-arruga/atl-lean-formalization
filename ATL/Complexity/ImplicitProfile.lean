import ATL.Encoding.GuardedWire
import ATL.Complexity.ATSPromiseGuess

/-! MC-010. Two independent blocks choose positions from the
menus in a single guarded row. Each word denotes a legal profile.
Out-of-range numbers select position zero. Thus universal strings
cannot win by manufacturing an illegal move. -/
namespace ATL.Complexity.Implicit
open Encoding Guarded Listed.Certificate ATSPromise
variable {k p q : Nat}

def action (d : Menus k) (z : Word) (i : Fin k) : Fin (d i).val :=
  let n := Guess.value z i.val
  if h : n < (d i).val then ⟨n,h⟩ else ⟨0,(d i).property⟩

def profile (d : Menus k) (z : Word) : Joint d := action d z

def witness {d : Menus k} (j : Joint d) := bits (pack (values j))

theorem onto {d : Menus k} (j : Joint d) : profile d (witness j) = j := by
  funext i
  simp [profile,action,witness,Guess.invert,values]

theorem short {d : Menus k} (j : Joint d) : (witness j).length ≤ Listed.choices d := by
  rw [witness,bits_length]
  exact GameBounds.sum_mono _ _ _ (fun i => (j i).isLt)

def merge {d : Menus k} (c : Fin k → Bool) (x y : Joint d) : Joint d :=
  fun i => if c i then x i else y i

theorem selected {d : Menus k} {c : Fin k → Bool} (x y : Joint d) {i : Fin k}
    (a : c i = true) : merge c x y i = x i := by simp [merge,a]

theorem outside {d : Menus k} {c : Fin k → Bool} (x y : Joint d) {i : Fin k}
    (a : c i = false) : merge c x y i = y i := by simp [merge,a]

def wins (r : Guarded.Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) :=
  ∃ x : Joint r.menus, ∀ y, u (r.program.run (merge c x y)) = true

theorem predecessor (s : Guarded.Input) (t : Fin s.states.val) (c : Fin s.players.val → Bool)
    (u : Fin s.states.val → Bool) :
    wins (s.rows t) c u ↔ s.model.cpre (fun a => c a = true) (fun i => u i = true) t := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i _ => x i,fun j a => ?_⟩
    have e : merge c x j = j := by
      funext i
      cases v : c i with
      | false => exact outside x j v
      | true => exact (selected x j v).trans (a i v).symm
    have g := h j
    rw [e] at g
    exact g
  · rintro ⟨m,h⟩
    obtain ⟨x,a⟩ := s.model.exists_completion _ _ m
    refine ⟨x,fun y => h (merge c x y) ?_⟩
    intro i v
    exact (selected (d:=(s.rows t).menus) x y v).trans (a i v)

end ATL.Complexity.Implicit
