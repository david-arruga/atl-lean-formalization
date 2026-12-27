import ATL.Complexity.ImplicitChallengeFormula

/-! Serialize the entire instance using polynomially clocked stack programs, then simulate on the ordinary tape. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat}

theorem emitAll {u : X → Nat} (a : Num C d) (b : Num C q) (c : Num C u)
    (h : ∀ x, q x+q x ≤ d x) (z : ∀ x, 0 < q x)
    {f : (x : X) → CNF.Form (d x)} (g : FormOf C f) :
    Emit C (fun x => output (h x) (u x) (f x) (z x)) := by
  have n := plus (plus b b) (constant C 2)
  have s := ATSPromise.Address.emit (i:=fun x => root (⟨q x-1,by have := z x; omega⟩ : Fin (q x)))
    n (sub b (constant C 1))
  have r := enumerate n (f:=fun x => printRow (h x) (f x))
    (emitRows (lift n a) (lift n b) (fun t => h t.1) (fun t => z t.1)
      (f:=fun t => f t.1) (lift n g) (t:=fun t => t.2) (index n))
  exact append (append (header (plus a (constant C 1))) (append (header (constant C 3))
    (append (header n) (append s r)))) (emitQuery a b c)

open ATSRetained ATSOracleTape.Setup
variable {n a : Nat} (M : Machine n a)

theorem timed (s j e : Nat) : HardWriter.Timed (writer M s j e) := by
  let i := ATSSequential.exponent s (j+1) e
  let B := source s j i
  let H := fun w : Word => (w.length+2)^i
  let p := fun w : Word => (w.length+2)^s
  let k := fun w : Word => (w.length+2)^j
  have t : Num B H := input B (some Axis.horizon)
  have x : Num B p := input B (some Axis.rounds)
  have y : Num B k := input B (some Axis.witness)
  have z : Emit B id := input B (some Axis.word)
  have l := plus (plus x x) y
  have u := emitAll (countNum n a t (plus l y)) x l (fun _ => by unfold ATSVerifier.count; omega)
    (fun _ => Nat.pow_pos (by omega)) (formulaOf M t (plus l y) z)
  apply Projection.port ((source_iff s j i _).mp u)
  intro g
  cases g

end ATL.Complexity.Implicit.Hard
