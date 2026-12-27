import ATL.Complexity.ImplicitProjection

/-! The first p variables of the tableau are precisely the
existential assignment. Universally quantifying over the remaining
variables tests every counterexample and every claimed computation. -/
namespace ATL.Complexity.Implicit.Projection
open Encoding ATSVerifier ATSClauses
variable {n a p k H : Nat} {V : Language} (M : Machine n a)

def tail (p k : Nat) (v : Assignment n a H (p+k)) : Word :=
  List.ofFn fun i : Fin k => ATSVerifier.read v ⟨p+i.val,by omega⟩

theorem decompose (x : Fin p → Bool) (v : Assignment n a H (p+k)) (e : fixed p x v) :
    unpack (p+k) (ATSVerifier.read v) = List.ofFn x ++ tail p k v := by
  rw [unpack,List.ofFn_add]
  apply congrArg (· ++ tail p k v)
  apply congrArg List.ofFn
  funext i
  exact e (ATSVerifier.witness n a H (Fin.castAdd k i).castSucc) i.isLt

theorem initial (H k : Nat) (w z : Word) (x : Fin p → Bool) :
    fixed p x (actual M H (prefixOf w) (fill (p+k) (List.ofFn x ++ z))) := by
  intro i l
  let j : Fin (p+k+1) := ⟨i.val,by omega⟩
  have t : i = ATSVerifier.witness n a H j := Fin.ext rfl
  have g := congrFun (read_actual M H (prefixOf w) (fill (p+k) (List.ofFn x ++ z))) j
  refine Eq.trans (congrArg (actual M H (prefixOf w) (fill (p+k) (List.ofFn x ++ z))) t)
    (g.trans ?_)
  simp [fill,j,l,List.getElem?_append_left (show i.val < (List.ofFn x).length by simpa)]

theorem iff_counter {d : Nat} (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (w : Word) (fit : 2*w.length+1+(p+k) ≤ H) (clock : (2*w.length+1+(p+k)+2)^d ≤ H)
    (x : Fin p → Bool) :
    (∃ v, fixed p x v ∧ CNF.Holds (formula M H (p+k) w) v) ↔
      ∃ z : Word, z.length = k ∧ V (prefixOf w ++ (List.ofFn x ++ z)) := by
  have b : (prefixOf w).length+(p+k) ≤ H := by rwa [prefix_length]
  have ok (z : Word) (l : z.length = k) :
      M.observe (prefixOf w ++ (List.ofFn x ++ z)) H = some true ↔
        V (prefixOf w ++ (List.ofFn x ++ z)) := by
    apply dec.accepts
    simpa only [List.length_append,prefix_length,List.length_ofFn,l] using clock
  constructor
  · rintro ⟨v,e,h⟩
    have r := sound M _ _ b h
    rw [decompose x v e] at r
    have l : (tail p k v).length = k := List.length_ofFn
    exact ⟨_,l,(ok _ l).mp r⟩
  · rintro ⟨z,l,e⟩
    refine ⟨_,initial M H k w z x,complete M _ _ b ?_⟩
    rw [unpack_fill _ (by simp [l])]
    exact (ok _ l).mpr e

end ATL.Complexity.Implicit.Projection
