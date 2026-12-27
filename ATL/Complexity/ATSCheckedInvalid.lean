import ATL.Complexity.ATSCheckedCases

/-! Rejecting the listed game domain includes malformed words and
semantic failure of the singleton law. Parsed invalidity alone has
a different total language. Both have ordinary NP verifiers. -/
namespace ATL.Complexity.ATSPromise
open Encoding Listed ATSRetained.Family

def fails (w z : Word) :=
  ∃ s, Wire.decode w = some s ∧ ∃ i, Invalid.bad (s.rows i) z

variable {X : Type} {C : Context X} {w z : X → Word}

def sourceOf (w : Word) (h : Parsed w) := (Wire.decode w).get h

theorem decodedAt (w : Word) (h : Parsed w) : Wire.decode w = some (sourceOf w h) :=
  (Option.some_get h).symm

theorem sourceView (h : Emit C w) (a : ∀ x, Parsed (w x)) :
    View C (fun x => sourceOf (w x) (a x)) := by
  have t (x : X) := ((Wire.decode_iff ..).mp (decodedAt (w x) (a x))).symm
  have e : Emit C (fun x => Wire.encode (sourceOf (w x) (a x))) := by simpa only [t] using h
  obtain ⟨k,p,q,i,r⟩ := fields _ e
  exact ⟨k,p,q,i,r⟩

theorem failureTest (clock : Num C C.size) (h : Emit C w) (g : Emit C z) :
    Test C (fun x => fails (w x) (z x)) := by
  have a : Test C (fun x => Parsed (w x)) := Test.bit (Checked.parsedBit h)
  let f := Subtype.val (p:=fun x => Parsed (w x))
  have b := Invalid.anyRow (sourceView (reindex f h) (fun y => y.property)) (reindex f g)
  have t := guarded clock a (q:=fun x => fails (w x) (z x)) (b.iff (by
    intro y
    simp only [fails,decodedAt (w y.val) y.property,Option.some.injEq]
    exact ⟨fun u => ⟨_,rfl,u⟩,by rintro ⟨s,rfl,u⟩; exact u⟩))
  exact t.iff (by
    intro x
    exact ⟨And.right,fun u => ⟨by obtain ⟨s,e,_⟩ := u; exact Option.isSome_iff_exists.mpr ⟨s,e⟩,u⟩⟩)

def InvalidCode (w : Word) := ∃ s, Wire.decode w = some s ∧ ¬ s.Valid

theorem failures (w : Word) :
    InvalidCode w ↔ ∃ z, z.length ≤ w.length ∧ fails w z := by
  constructor
  · rintro ⟨s,d,u⟩
    obtain ⟨i,e⟩ := Classical.not_forall.mp u
    obtain ⟨z,l,b⟩ := Invalid.witness _ e
    have m := ATSQuery.row_budget s i
    rw [← (Wire.decode_iff ..).mp d] at m
    exact ⟨z,by omega,s,d,i,b⟩
  · rintro ⟨z,_,s,d,i,b⟩
    exact ⟨s,d,fun h => Invalid.unsoundRow _ _ b (h i)⟩

theorem illegal (w : Word) :
    ¬ ATSSNSAT.Input.Legal w ↔ ¬ Parsed w ∨ InvalidCode w := by
  unfold ATSSNSAT.Input.Legal Parsed InvalidCode
  cases Wire.decode w <;> simp

end ATL.Complexity.ATSPromise
