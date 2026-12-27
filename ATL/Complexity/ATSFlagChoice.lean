import ATL.Complexity.ATSFlagVolume

/-! Gating each clause with its length selector. The common variable
space begins after all selectors. The first selector is for length zero. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses Access ATSVerifier.Family
variable {X : Type} {C : Context X} {k m t : X → Nat}

theorem shift {l : (x : X) → CNF.Lit (t x)} (a : Num C k)
    (h : Emit C (fun x => lit (l x))) :
    Emit C (fun x => atom (k x+(l x).1.val) (l x).2) := by
  have v := atom_index (n:=fun x => (l x).1.val) (b:=fun x => (l x).2) h
  have b := atom_sign (n:=fun x => (l x).1.val) (b:=fun x => (l x).2) h
  exact atom_emit (plus a v) b

theorem gatedClause {i : (x : X) → Fin (k x)}
    (a : Num C k) (p : Num C (fun x => (i x).val)) (h : ∀ x, t x ≤ m x)
    {c : (x : X) → List (CNF.Lit (t x))} (u : ClauseOf C c) :
    ClauseOf C (m:=fun x => k x+m x) (fun x =>
      (Choice.selector (m x) (i x),false) ::
      (c x).map (fun l => (Choice.embed (k x) (h x) l.1,l.2))) := by
  unfold ClauseOf VectorOf
  simp only [sequence,List.flatMap_cons,List.flatMap_map]
  apply append (frame (atom_emit p (letter C false)))
  exact u.each (f:=fun x l => ATSFlagScan.flags (atom (k x+l.1.val) l.2))
    (frame (shift (C:=extend u.length) (k:=fun z => k z.1) (t:=fun z => t z.1)
      (l:=fun z => (c z.1).get z.2) (lift u.length a) u.current))

theorem gated {i : (x : X) → Fin (k x)}
    (a : Num C k) (p : Num C (fun x => (i x).val)) (h : ∀ x, t x ≤ m x)
    {f : (x : X) → CNF.Form (t x)} (u : FormOf C f) :
    FormOf C (m:=fun x => k x+m x) (fun x => Choice.gate (h x) (i x) (f x)) := by
  unfold FormOf VectorOf
  simp only [Choice.gate,sequence,List.flatMap_map]
  apply u.each (f:=fun x c => ATSFlagScan.flags (sequence lit
    ((Choice.selector (m x) (i x),false) ::
      c.map (fun l => (Choice.embed (k x) (h x) l.1,l.2)))))
  exact frame (gatedClause (C:=extend u.length) (k:=fun z => k z.1) (m:=fun z => m z.1)
    (t:=fun z => t z.1) (i:=fun z => i z.1) (c:=fun z => (f z.1).get z.2)
    (lift u.length a) (lift u.length p) (fun z => h z.1) u.current)

theorem pick (a : Num C k) (m : X → Nat) :
    ClauseOf C (m:=fun x => k x+m x) (fun x => Choice.pick (k x) (m x)) := by
  unfold ClauseOf VectorOf
  simp only [Choice.pick,sequence,List.flatMap_map]
  exact enumerate a (f:=fun _ i => ATSFlagScan.flags (atom i.val true))
    (frame (atom_emit (index a) (letter _ true)))

theorem combine (a : Num C k) {s : (x : X) → Fin (k x) → Nat}
    (h : ∀ x i, s x i ≤ m x) {f : (x : X) → (i : Fin (k x)) → CNF.Form (s x i)}
    (u : FormOf (extend a) (m:=fun z => s z.1 z.2) (fun z => f z.1 z.2)) :
    FormOf C (m:=fun x => k x+m x) (fun x => Choice.combine (h x) (f x)) := by
  unfold FormOf VectorOf
  simp only [Choice.combine,sequence,List.flatMap_cons,List.flatMap_assoc]
  apply append (frame (pick a m))
  exact enumerate a (f:=fun x i => sequence (sequence lit) (Choice.gate (h x i) i (f x i)))
    (gated (C:=extend a) (k:=fun z => k z.1) (t:=fun z => s z.1 z.2) (m:=fun z => m z.1)
      (i:=fun z => z.2) (lift a a) (index a) (fun z => h z.1 z.2) u)

end ATL.Complexity.ATSRetained.Family
