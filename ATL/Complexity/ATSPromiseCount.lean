import ATL.Complexity.ATSPromiseDestination

/-! A total unary header reader. A zero count is valid for an
empty proposal. A separate bit handles strictly positive dimensions. -/
namespace ATL.Complexity.ATSPromise.Count
open Encoding ATSRetained.Family
open ATSPrintIndex (unary)

def amount (w : Word) := Guess.value w 0
def rest (w : Word) := w.drop (amount w + 1)

theorem split (n : Nat) (w : Word) : putHeader n w = unary n ++ false :: w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unary,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons true) ih

theorem fields {w r : Word} {n : Nat} (h : readHeader w = some (n,r)) :
    amount w = n ∧ rest w = r := by
  rw [(readHeader_iff ..).mp h]
  have e : amount (putHeader n r) = n := by rw [amount,split,Guess.block,if_pos rfl]
  refine ⟨e,?_⟩
  have l : (unary n ++ [false]).length = n+1 := by simp [unary]
  rw [rest,e,split,← l,show unary n ++ false :: r = (unary n ++ [false]) ++ r by simp,List.drop_left]

theorem complete (w : Word) :
    (readHeader w).isSome = true ↔ w = unary (amount w) ++ false :: rest w := by
  rw [← split]
  constructor
  · intro a
    obtain ⟨⟨n,r⟩,h⟩ := Option.isSome_iff_exists.mp a
    rw [(fields h).1,(fields h).2]
    exact (readHeader_iff ..).mp h
  · intro h
    exact Option.isSome_iff_exists.mpr ⟨_,(readHeader_iff ..).mpr h⟩

theorem read {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) :
    Bit C (fun x => (readHeader (w x)).isSome) ∧
    Bit C (fun x => (readHeader (w x)).isSome && decide (0 < amount (w x))) ∧
    Num C (fun x => amount (w x)) ∧ Emit C (fun x => rest (w x)) := by
  have a : Num C (fun x => amount (w x)) := Guess.read h (constant C 0)
  have d : Emit C (fun x => rest (w x)) := suffix (plus a (constant C 1)) h (fun _ => false) true
  have e := Guess.eqTest h (append a (append (letter C false) d))
  have b : Bit C (fun x => (readHeader (w x)).isSome) :=
    (e.iff (q:=fun x => (readHeader (w x)).isSome = true) (fun x => (complete (w x)).symm)).toBit
  exact ⟨b,gate (· && ·) b (lt (constant C 0) a),a,d⟩

end ATL.Complexity.ATSPromise.Count
