import ATL.Complexity.MaskDigit

/-! Extract only delimiter bits. Their positions depend on the
shape and stay fixed when the counter is advanced or reset. -/
namespace ATL.Complexity.MaskStream
open WidthControl MenuCarry MenuSweep PairCell MaskControl LeftWindow DecisionLink
  Encoding MenuLayout

def flags (m : Bits) (i : Int) : Digits → List Bool
  | [] => []
  | (u,a)::ds => m i :: flags m (i-(digit u a).length) ds

theorem stable (m : Bits) (i : Int) (ds : Digits) :
    flags m i ds = flags m i (reset ds) := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨u,a⟩ := d
    rw [reset,flags,flags,MenuSweep.size,MenuSweep.size,Nat.zero_add,ih]

theorem fixed {k : Nat} {d : Menus k} {ds : Digits} (h : Ready d ds) (m : Bits) (i : Int) :
    flags m i ds = flags m i (fresh d) := by
  rw [stable,show reset ds = fresh d from h]

theorem run {s v : Tape 3} {i : Int} (m : Bits) (ds es : Digits)
    (same : reset ds = reset es) (h : Has s i (marks ds)) (g : Has v i (marks es))
    (ok prev : Bool) :
    ∃ last, Segment (tape m s v) i (marks ds).length (scan ok prev)
      (scan (ok && DigitAgreement.check (flags m i ds) ds es) last) := by
  induction ds generalizing es i ok prev with
  | nil =>
    cases es with
    | nil => exact ⟨prev,by simpa [marks,flags,DigitAgreement.check] using empty (scan ok prev) i (tape m s v)⟩
    | cons => simp [reset] at same
  | cons x ds ih =>
    obtain ⟨u,a⟩ := x
    cases es with
    | nil => simp [reset] at same
    | cons y es =>
      obtain ⟨j,r⟩ := y
      simp only [reset,List.cons.injEq,Prod.mk.injEq] at same
      have e : u+a = j+r := same.1.2
      rw [marks,LeftWindow.append] at h g
      have p := MaskDigit.digitScan m e h.1 g.1 ok prev
      have l : (digit j r).length = (digit u a).length := by rw [MenuSweep.size,MenuSweep.size,e]
      rw [l] at g
      obtain ⟨last,t⟩ := ih es same.2 h.2 g.2 (ok && (!(m i) || u == j)) (m i)
      rw [marks,List.length_append,flags,DigitAgreement.check,← Bool.and_assoc]
      exact ⟨last,MaskControl.append p t⟩

end ATL.Complexity.MaskStream
