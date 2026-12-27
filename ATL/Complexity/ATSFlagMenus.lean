import ATL.Complexity.ATSFlagCandidates

/-! Every non-root action uses the same singleton comparison.
It compares the clause and all three pattern bits. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses ATSFlagScan

variable {X : Type} {C : Context X} {m n : X → Nat}
  {g : (x : X) → Instance (m x) (n x)}

theorem finEqual {i j : (x : X) → Fin (n x)}
    (a : Num C (fun x => (i x).val)) (b : Num C (fun x => (j x).val)) :
    Bit C (fun x => i x == j x) := by
  have eq (x : X) : (i x == j x) = ((i x).val == (j x).val) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  simp only [eq]
  exact equal a b

def self {n : Nat} (j : Fin n) (b : Pattern) :=
  (states n).map (One.same (some (j,b)))

theorem sink (cnt : Num C n) {j : (x : X) → Fin (n x)}
    (a : Num C (fun x => (j x).val)) (b : Pattern) :
    Emit C (fun x => flags (self (j x) b)) := by
  apply choices cnt (f:=fun x => One.same (some (j x,b))) (letter C false)
  intro c
  have e := finEqual (C:=extend cnt) (n:=fun t => n t.1)
    (i:=fun t => j t.1) (j:=fun t => t.2) (lift cnt a) (index cnt)
  exact gate (· && ·) e (letter _ ((List.finRange 3).all (fun i => b i == c i)))

theorem variableAction (a : Available C g) {k : (x : X) → Fin (m x)}
    (p : Num C (fun x => (k x).val)) (v : Bool) :
    Emit C (fun x => flags (One.choices (g x) none (some (k x)) v)) := by
  apply choices a.count (f:=fun x => bit (g x) (some (k x)) v) (letter C false)
  intro b
  exact (a.up a.count).test (j:=fun t => t.2) (index a.count) (k:=fun t => k t.1)
    (lift a.count p) b v

theorem challengerAction (a : Available C g) {j : (x : X) → Fin (n x)}
    (p : Num C (fun x => (j x).val)) :
    Emit C (fun x => flags (One.choices (g x) none none (j x))) := by
  apply choices a.count (f:=fun x => bit (g x) none (j x)) (letter C false)
  intro _
  exact finEqual (C:=extend a.count) (n:=fun t => n t.1)
    (i:=fun t => t.2) (j:=fun t => j t.1) (index a.count) (lift a.count p)

theorem tag {u : X → Word} (a : Emit C u) : Emit C (fun x => true :: u x) :=
  append (letter C true) a

theorem two {x y : X → Word} (a : Emit C (fun t => flags (x t)))
    (b : Emit C (fun t => flags (y t))) :
    Emit C (fun t => menu [x t,y t]) := by
  simp only [ATSFlagScan.menu,pack_cons]
  exact tag (append a (tag (append b (fixed C [false]))))

theorem challengeMenu (cnt : Num C n) {f : (x : X) → Fin (n x) → Word}
    (a : Emit (extend cnt) (fun t => flags (f t.1 t.2))) :
    Emit C (fun x => menu ((List.finRange (n x)).map (f x))) := by
  simp only [ATSFlagScan.menu,pack,List.flatMap_map]
  exact append (enumerate cnt (f:=fun x i => true :: flags (f x i)) (tag a))
    (fixed C [false])

end ATL.Complexity.ATSRetained.Family
