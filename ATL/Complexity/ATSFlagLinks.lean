import ATL.Complexity.ATSFlagChain

/-! A chain is produced directly from its ordered literal packets.
The initial and final unit packets survive even for an empty clause. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses Access
variable {X : Type} {C : Context X} {m b t : X → Nat}

abbrev ClauseOf (C : Context X) {m : X → Nat} (c : (x : X) → List (CNF.Lit (m x))) :=
  VectorOf C (A:=fun x => CNF.Lit (m x)) (fun _ => lit) c

abbrev FormOf (C : Context X) {m : X → Nat} (f : (x : X) → CNF.Form (m x)) :=
  VectorOf C (A:=fun x => List (CNF.Lit (m x))) (fun _ => sequence lit) f

theorem minimum (a : Num C t) (h : Num C b) : Num C (fun x => min (t x) (b x)) := by
  have eq (x : X) : min (t x) (b x) = t x - (t x - b x) := by omega
  simp only [eq]
  exact sub a (sub a h)

theorem auxiliary (a : Num C m) (h : Num C b) (p : Num C t) (v : Bool) :
    Emit C (fun x => lit (CNF.aux (m x) (b x) (t x),v)) :=
  atom_emit (plus a (minimum p h)) (letter C v)

theorem unitPacket (a : Num C m) (h : Num C b) (p : Num C t) (v : Bool) :
    Emit C (fun x => units (m x) (b x) (t x) v) :=
  triple_emit (c:=fun x => CNF.unit (CNF.aux (m x) (b x) (t x)) v)
    (fun _ => auxiliary a h p v)

theorem tautPacket (a : Num C m) (h : Num C b) :
    Emit C (fun x => triple (CNF.taut (m x) (b x))) := by
  apply triple_emit
  intro i
  unfold CNF.taut CNF.triple
  split
  · exact auxiliary a h h false
  split <;> first | exact auxiliary a h h false | exact auxiliary a h h true

theorem linkPacket (a : Num C m) (h : Num C b) (p : Num C t)
    {l : (x : X) → CNF.Lit (m x)} (u : Emit C (fun x => lit (l x))) :
    Emit C (fun x => triple (CNF.link (b x) (t x) (l x))) := by
  apply triple_emit
  intro i
  by_cases e : i.val = 0
  · simp only [CNF.link,CNF.triple,e,↓reduceIte]
    exact auxiliary a h p false
  by_cases d : i.val = 1
  · simp only [CNF.link,CNF.triple,d,↓reduceIte]
    exact u
  simp only [CNF.link,CNF.triple,e,d,↓reduceIte]
  exact auxiliary a h (plus p (constant C 1)) true

theorem groupPacket (a : Num C m) (h : Num C b) (p : Num C t)
    {c : (x : X) → List (CNF.Lit (m x))} (u : ClauseOf C c) :
    ArrayOf C id (fun x => group (b x) (t x) (c x)) := by
  unfold group
  apply cons (code:=id) (unitPacket a h p true)
  apply join _ (one (code:=id) (unitPacket a h (plus p u.length) false))
  apply tabulate (code:=id) u.length (f:=fun x i => triple (CNF.link (b x) (t x+i.val) ((c x).get i)))
  exact linkPacket (C:=extend u.length) (m:=fun z => m z.1) (b:=fun z => b z.1)
    (lift u.length a) (lift u.length h)
    (plus (lift u.length p) (index u.length)) (l:=fun z => (c z.1).get z.2) u.current

end ATL.Complexity.ATSRetained.Family
