import ATL.Encoding.ListedProjectMenu

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

open Forward
open Forward.Stack (Op update)
open Forward.Physical (place move beginOp endOp Tape Command)

inductive Phase where
  | fetch (p : PC)
  | commit (p : PC) (ops : Bank Op)
  deriving DecidableEq, Repr

abbrev System := Phase × Bank Tape

def transition : Phase → Bank Cell → Phase × Bank Command
  | .fetch p,h =>
    let z := rule p h
    (.commit z.1 z.2,zip beginOp z.2 h)
  | .commit p ops,h => (.fetch p,zip endOp ops h)

def verdict : Phase → Option Bool
  | .fetch p => answer p
  | .commit .. => none

def pulse (m : System) : System :=
  if (verdict m.1).isSome then m else
    let r := transition m.1 (map Physical.scan m.2)
    (r.1,zip move m.2 r.2)

def run : Nat → System → System
  | 0,m => m
  | n+1,m => run n (pulse m)

def install (m : Config) : System := (.fetch m.1,map place m.2)

theorem realize (s : Store) (ops : Bank Op) :
    let a := map place s
    let b := zip move a (zip beginOp ops (map Physical.scan a))
    zip move b (zip endOp ops (map Physical.scan b)) = map place (zip update ops s) := by
  simp only [map,zip,Physical.realize]

theorem double (m : Config) (live : answer m.1 = none) :
    pulse (pulse (install m)) = install (step m) ∧
    verdict (pulse (install m)).1 = none := by
  have e : map Physical.scan (map place m.2) = map List.head? m.2 := by
    simp only [map,Physical.top]
  have z := realize m.2 (rule m.1 (map List.head? m.2)).2
  dsimp only at z
  rw [e] at z
  simp only [pulse,install,verdict,live,Option.isSome_none,Bool.false_eq_true,if_false,
    transition,e,step,z,and_self]

def First (a : Config) (t : Nat) (ok : Bool) (s : Store) : Prop :=
  run t (install a) = install (.done ok,s) ∧
  ∀ n, n < t → verdict (run n (install a)).1 = none

theorem physical {a t b s} (h : Steps a t (.done b,s)) : First a (2*t) b s := by
  suffices ∀ {x y k}, Steps x k y →
      run (2*k) (install x) = install y ∧
      ∀ n, n < 2*k → verdict (run n (install x)).1 = none from this h
  intro x y k path
  induction path with
  | refl => exact ⟨rfl,fun _ h => by omega⟩
  | @more a n c live _ ih =>
    obtain ⟨e,odd⟩ := double a live
    rw [Nat.mul_succ,run,run,e]
    refine ⟨ih.1,?_⟩
    intro i hi
    match i with
    | 0 => exact live
    | 1 => exact odd
    | j+2 => rw [run,run,e]; exact ih.2 j (by omega)

theorem selector {q : Nat} (xs : List (List (Fin q))) (w u o : Word) :
    First (.field,store q (menuBits xs ++ w) [] [] u o 0) (2*duration xs u)
      (found xs u) (store q (menuBits xs ++ w) [] [] [] (output xs u o) 0) :=
  physical (solo xs w u o)

end ATL.Encoding.Listed.Wire.Pull.Project
