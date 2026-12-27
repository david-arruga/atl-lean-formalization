import ATL.Complexity.ATSSeqFlagCompare

/-! A variable action uses the clause at the source round even when
the candidate pattern is at a different round. Root and negative
candidates use the two polarities of an earlier answer. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT
variable {X Y : Type} {C : Context X} {D : Context Y} {m n p : X → Nat}
  {g : (x : X) → Instance (m x) (n x) (p x)} {s t : Point n p} {r : Coord p}

abbrev Variable (m p : X → Nat) := (x : X) → Var (m x) (p x)
abbrev Known (C : Context X) {m p : X → Nat} (a : Variable m p) :=
  Num C (fun x => number (a x))

theorem mismatch {a b : Variable m p} (u : Known C a) (v : Known C b) (d : Bool) :
    Bit C (fun x => decide (a x ≠ b x) || d) := by
  have eq (x : X) : (decide (a x ≠ b x) || d) = (!(number (a x) == number (b x)) || d) := by
    apply Bool.eq_iff_iff.mpr
    simp [injective]
  simp only [eq]
  exact gate (fun z w => !z || w) (equal u v) (letter C d)

theorem permit (h : Ready C g) (u : Paid C r) {a : Variable m p}
    (v : Known C a) (d : Bool) (b : Named C t) :
    Bit C (fun x => permits (g x) (r x) (a x) d (t x)) := by
  cases b with
  | mid => exact letter C false
  | root i hi =>
    exact mismatch (b:=fun x => .inr (i x)) v (plus h.vars hi) d
  | neg i hi =>
    exact mismatch (b:=fun x => .inr (i x)) v (plus h.vars hi) (!d)
  | pat _ j c _ hj =>
    simp only [permits]
    apply allBits
    intro i
    let l := fun x => (g x).clause (r x) (j x) i
    have e : Known C (m:=m) (p:=p) (fun x => (l x).1) :=
      atom_index (n:=fun x => number (l x).1) (b:=fun x => (l x).2)
        (h.fetch (r:=r) (j:=j) u hj i)
    exact mismatch e v (c i == d)

theorem labelBit (h : Ready C g) (u : Named C s) (k : Fin 2) :
    Bit C (fun x => label (g x) (s x) k) := by
  cases u with
  | mid => exact letter C (k == 0)
  | pat r j b hr hj =>
    simp only [label]
    apply gate (· && ·) (letter C (k == 1))
    apply anyBit
    intro i
    let l := fun x => (g x).clause (r x) (j x) i
    have e : Bit C (fun x => (l x).2) :=
      atom_sign (n:=fun x => number (l x).1) (b:=fun x => (l x).2)
        (h.fetch (r:=r) (j:=j) hr hj i)
    exact gate (· == ·) (letter C (b i)) e
  | _ => exact letter C false

theorem variableBit (h : Ready C g) (u : Named C s) {a : Variable m p}
    (v : Known C a) (d : Bool) (b : Named C t) :
    Bit C (fun x => allowed (g x) (s x) (some (a x)) d (t x)) := by
  cases u with
  | root r hr => exact permit h hr v d b
  | neg r hr => exact same b (.mid r hr)
  | mid r hr => exact same b (.root r hr)
  | pat r j c hr hj => exact same b (.pat r j c hr hj)

theorem challengeBit (g : (x : X) → Instance (m x) (n x) (p x))
    (u : Named C s) {j : Coord n} (v : Paid C j) (b : Named C t) :
    Bit C (fun x => allowed (g x) (s x) none (.inl (j x)) (t x)) := by
  cases u with
  | root r hr => exact challenge hr v b
  | neg r hr => exact same b (.mid r hr)
  | mid r hr => exact same b (.root r hr)
  | pat r k c hr hk => exact same b (.pat r k c hr hk)

theorem historyBit (g : (x : X) → Instance (m x) (n x) (p x))
    (u : Named C s) {j : Coord p} (v : Paid C j) (b : Named C t) :
    Bit C (fun x => allowed (g x) (s x) none (.inr (j x)) (t x)) := by
  cases u with
  | root r hr => exact history (g:=g) hr v b
  | neg r hr => exact same b (.mid r hr)
  | mid r hr => exact same b (.root r hr)
  | pat r k c hr hk => exact same b (.pat r k c hr hk)

end ATL.Complexity.ATSRetained.Family.Level
