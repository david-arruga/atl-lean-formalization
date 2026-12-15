import ATL.Complexity.PaintLoop

/-! A specification of the mask after distribution. Only actual
delimiter positions can acquire a true bit. -/
namespace ATL.Complexity.MaskStencil
open PairCell Encoding MenuLayout MenuSweep MaskStream MenuCarry PaintBoard LeftWindow WidthPass

def clear : Bits := fun _ => false

def pattern (i : Int) : Digits → Word → Bits
  | (p,q)::ds,b::bs => fun j => if j = i then b else pattern (i-(digit p q).length) ds bs j
  | _,_ => clear

theorem congruent (m t : Bits) (i : Int) (ds : Digits)
    (eq : ∀ j, j ≤ i → m j = t j) : flags m i ds = flags t i ds := by
  induction ds generalizing i with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨u,a⟩ := x
    rw [flags,flags,eq i (by omega),ih _ (fun j l => eq j (by omega))]

theorem covers (i : Int) (ds : Digits) (w : Word) (len : ds.length = w.length) :
    flags (pattern i ds w) i ds = w := by
  induction ds generalizing i w with
  | nil => cases w <;> simp_all [flags]
  | cons x ds ih =>
    obtain ⟨u,a⟩ := x
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [flags,pattern,if_true]
      apply congrArg (List.cons b)
      apply Eq.trans _ (ih (i-(digit u a).length) w (by simpa using len))
      apply congruent
      intro j le
      rw [MenuSweep.size] at le
      exact if_neg (by omega)

theorem clean (i : Int) (ds : Digits) (w : Word) (len : ds.length = w.length) :
    flags clear i ds = w.map (fun _ => false) := by
  induction ds generalizing i w with
  | nil => cases w <;> simp_all [flags]
  | cons x ds ih =>
    obtain ⟨u,a⟩ := x
    cases w with
    | nil => simp at len
    | cons b w =>
      rw [flags,List.map_cons,ih _ w (by simpa using len)]
      rfl

theorem support {v : DecisionLink.Tape 3} (i : Int) (ds : Digits) (w : Word)
    (h : Has v i (marks ds)) (j : Int) (e : pattern i ds w j = true) :
    v j = zero ∧ i-(marks ds).length < j ∧ j ≤ i := by
  induction ds generalizing i w with
  | nil => contradiction
  | cons x ds ih =>
    obtain ⟨u,a⟩ := x
    cases w with
    | nil => contradiction
    | cons b w =>
      rw [marks,LeftWindow.append] at h
      rw [marks,List.length_append,Int.natCast_add]
      simp only [pattern] at e
      split at e
      · subst j
        rw [UnaryAgreement.split,Has] at h
        exact ⟨h.1.1,by rw [MenuSweep.size]; omega,by omega⟩
      · obtain ⟨a,b,c⟩ := ih _ w h.2 e
        exact ⟨a,by omega,by omega⟩

end ATL.Complexity.MaskStencil
