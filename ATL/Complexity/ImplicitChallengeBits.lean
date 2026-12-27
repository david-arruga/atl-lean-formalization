import ATL.Complexity.ImplicitChallengePrint

/-! Emit each challenge group using three guarded rules in order, at the common destination width. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat}

def instruction (t : Guard m × Fin p) := Wire.put t.1 [] ++ putIndex t.2 []

theorem header {n : X → Nat} (a : Num C n) : Emit C (fun x => putHeader (n x) []) := by
  simp only [ATSPromise.Count.split]
  exact append a (letter C false)

theorem atom {i : (x : X) → Fin (d x)} {n : X → Nat} (a : Num C d)
    (b : Num C (fun x => (i x).val)) (c : Num C n) :
    Emit C (fun x => Wire.put (.atom (i x) (n x)) []) := by
  change Emit C (fun x => [false,false,true] ++ putIndex (i x) (putHeader (n x) []))
  have e (x : X) : putIndex (i x) (putHeader (n x) []) =
      putIndex (i x) [] ++ putHeader (n x) [] := putIndex_append _ [] _
  simp only [e]
  exact append (fixed C _) (append (ATSPromise.Address.emit a b) (header c))

theorem pairGuard {g f : (x : X) → Guard (d x)}
    (a : Emit C (fun x => Wire.put (g x) [])) (b : Emit C (fun x => Wire.put (f x) [])) :
    Emit C (fun x => Wire.put (.conj (g x) (f x)) []) := by
  have e (x : X) : Wire.put (.conj (g x) (f x)) [] =
      [false,true,true] ++ (Wire.put (g x) [] ++ Wire.put (f x) []) := by
    rw [← Wire.append]; rfl
  simp only [e]
  exact append (fixed C _) (append a b)

theorem groupBits (a : Num C d) (b : Num C q) (h : ∀ x, q x+q x ≤ d x)
    {r i : (x : X) → Fin (q x)} (s : Num C (fun x => (r x).val)) (j : Num C (fun x => (i x).val)) :
    Emit C (fun x => (group (h x) (r x) (i x)).flatMap instruction) := by
  let z := constant C 1
  have k := plus a z
  have n := plus (plus b b) (constant C 2)
  have c := atom (i:=fun x => Fin.last (d x)) k a j
  have e : Num C (fun x => (ATSSequential.present (r x) (i x)).toNat) := by
    have t := branch (lt j s) z (constant C 0)
    have u (x : X) : ATSPrintIndex.unary (ATSSequential.present (r x) (i x)).toNat =
        if decide ((i x).val < (r x).val) then ATSPrintIndex.unary 1 else ATSPrintIndex.unary 0 := by
      unfold ATSSequential.present
      cases decide ((i x).val < (r x).val) <;> rfl
    simp only [Num,u]
    exact t
  have f := atom (i:=fun x => (flag (h x) (i x)).castSucc) k j e
  have g := atom (i:=fun x => (prior (h x) (i x)).castSucc) k (plus b j) z
  have bad := ATSPromise.Address.emit (i:=fun x => no (q x)) n (plus (plus b b) z)
  have good := ATSPromise.Address.emit (i:=fun x => yes (q x)) n (plus b b)
  have t := ATSPromise.Address.emit (i:=fun x => root (i x)) n j
  have u := ATSPromise.Address.emit (i:=fun x => neg (i x)) n (plus b j)
  have dist {n : Nat} (a b : Fin n) (p : Prop) [Decidable p] : putIndex (if p then a else b) [] =
      if p then putIndex a [] else putIndex b [] := by split <;> rfl
  have pos : Emit C (fun x => putIndex (target (r x) (i x) true) []) := by
    simpa only [target,if_true,decide_eq_true_eq,dist] using branch (lt j s) t bad
  have minus : Emit C (fun x => putIndex (target (r x) (i x) false) []) := by
    simpa only [target,Bool.false_eq_true,if_false,decide_eq_true_eq,dist] using branch (lt j s) u good
  have nf : Emit C (fun x => Wire.put (.neg (.atom (flag (h x) (i x)).castSucc
      (ATSSequential.present (r x) (i x)).toNat)) []) := append (fixed C [false,true,false]) f
  simp only [group,List.flatMap_cons,List.flatMap_nil,List.append_nil,instruction]
  exact append (append (pairGuard c nf) bad) (append (append (pairGuard c g) pos) (append c minus))

end ATL.Complexity.Implicit.Hard
