import ATL.Complexity.ImplicitChallengeBits

/-! Emit the rule count, indexed challenge groups, final tableau rule and fallback. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat}

theorem groupsLength (h : p+p ≤ m) (r : Fin p) (is : List (Fin p)) :
    (is.flatMap (group h r)).length = is.length + is.length + is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have e : (group h r i).length = 3 := rfl
    omega

theorem emitProgram (a : Num C d) (b : Num C q) (h : ∀ x, q x+q x ≤ d x)
    {r : (x : X) → Fin (q x)} (s : Num C (fun x => (r x).val))
    {f : (x : X) → CNF.Form (d x)} (g : FormOf C f) :
    Emit C (fun x => (Wire.program (d x+1) (q x+q x+2)).bits (program (h x) (f x) (r x))) := by
  have t := enumerate b (f:=fun x i => (group (h x) (r x) i).flatMap instruction)
    (groupBits (lift b a) (lift b b) (fun u => h u.1) (r:=fun u => r u.1) (i:=fun u => u.2)
      (lift b s) (index b))
  have n := plus (plus b b) (constant C 2)
  have noBit := ATSPromise.Address.emit (i:=fun x => no (q x)) n (plus (plus b b) (constant C 1))
  have yesBit := ATSPromise.Address.emit (i:=fun x => yes (q x)) n (plus b b)
  change Emit C (fun x => (putHeader (program (h x) (f x) (r x)).rules.length [] ++
      (program (h x) (f x) (r x)).rules.flatMap instruction) ++ putIndex (no (q x)) [])
  simp only [program,List.length_append,groupsLength,List.length_finRange,
    List.length_cons,List.length_nil,List.flatMap_append,List.flatMap_assoc,List.flatMap_singleton]
  exact append (append (header (plus (plus (plus b b) b) (constant C 1)))
    (append t (append (emitGuard a g) yesBit))) noBit

def menuWord (m p : Nat) :=
  (List.finRange (m+1)).flatMap fun i => putHeader (menus m p i).val []

theorem emitMenus (a : Num C d) (b : Num C q) :
    Emit C (fun x => menuWord (d x) (q x)) := by
  have e (m p : Nat) (i : Fin (m+1)) :
      putHeader (menus m p i).val [] = if decide (i.val < m) then [true,true,false]
        else putHeader (p+1) [] := by
    induction i using Fin.lastCases with
    | last => simp [menus]
    | cast j => simp [menus]; rfl
  unfold menuWord
  simp only [e]
  have k := plus a (constant C 1)
  exact enumerate k (branch (lt (index k) (lift k a)) (fixed _ [true,true,false])
    (lift k (header (plus b (constant C 1)))))

end ATL.Complexity.Implicit.Hard
