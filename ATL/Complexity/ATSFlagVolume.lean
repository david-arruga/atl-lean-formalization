import ATL.Complexity.ATSFlagLinks

/-! Prefix volumes are recomputed by counted passes. No random access
to a prefix sum or to an individual clause is assumed. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses Access
open ATSPrintIndex (unary)
variable {X : Type} {A : X → Type} {C : Context X}
  {code : (x : X) → A x → Word} {xs : (x : X) → List (A x)} {n m : X → Nat}

theorem VectorOf.take (a : VectorOf C code xs) (h : Num C n)
    (le : ∀ x, n x ≤ (xs x).length) :
    VectorOf C code (fun x => (xs x).take (n x)) := by
  let f := fun (x : X) (i : Fin (n x)) =>
    ATSFlagScan.flags (code x ((xs x).get ⟨i.val,Nat.lt_of_lt_of_le i.isLt (le x)⟩))
  have eq (x : X) : sequence (code x) ((xs x).take (n x)) = (List.finRange (n x)).flatMap (f x) := by
    have e : (xs x).take (n x) = (List.finRange (n x)).map
        (fun i => (xs x).get ⟨i.val,Nat.lt_of_lt_of_le i.isLt (le x)⟩) := by
      apply List.ext_getElem <;> simp [Nat.min_eq_left (le x)]
    rw [e,sequence,List.flatMap_map]
  unfold VectorOf
  simp only [eq]
  exact enumerate h (f:=f) (frame ((a.up h).get (index h)
    (fun t => Nat.lt_of_lt_of_le t.2.isLt (le t.1))))

theorem measure (m : Nat) (f : CNF.Form m) :
    unary (CNF.volume f) = f.flatMap (fun c => unary (c.length+1)) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [CNF.volume_cons,List.flatMap_cons,← ih,unary,unary,unary,
      List.replicate_append_replicate]

variable {f : (x : X) → CNF.Form (m x)}

theorem volume (a : FormOf C f) : Num C (fun x => CNF.volume (f x)) := by
  unfold Num
  simp only [measure]
  apply a.each (f:=fun _ c => unary (c.length+1))
  have u : ClauseOf (extend a.length) (m:=fun z => m z.1)
      (fun z => (f z.1).get z.2) := a.current
  exact plus u.length (constant _ 1)

theorem translate (a : Num C m) (p : FormOf C f) :
    ArrayOf C id (fun x => table (CNF.translate (f x))) := by
  simp only [table_rows]
  have v := volume p
  apply join _ (one (code:=id) (tautPacket a v))
  simp only [groups,Nat.zero_add]
  apply flatten p.length (f:=fun x i =>
    group (CNF.volume (f x)) (CNF.volume ((f x).take i.val)) ((f x).get i))
  have pref := (p.up p.length).take (index p.length) (fun t => Nat.le_of_lt t.2.isLt)
  exact groupPacket (C:=extend p.length) (m:=fun t => m t.1)
    (b:=fun t => CNF.volume (f t.1)) (c:=fun t => (f t.1).get t.2)
    (lift p.length a) (lift p.length v) (volume pref) p.current

end ATL.Complexity.ATSRetained.Family
