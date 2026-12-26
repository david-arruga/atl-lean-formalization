import ATL.Complexity.CPreHeader
import ATL.Complexity.CPreSize

/-! One circuit per input length. Terminated unary dimensions precede
the unchanged payload. The size proof counts each of the N³ candidate
subcircuits, each fully expanded and guarded by its own tag. -/
namespace ATL.CPreCircuit
open Net

def length (k q p : Nat) := headLen k q p + rawLength k q p

abbrev Shape (N k q p : Nat) := 0 < k ∧ 0 < q ∧ 2 ≤ p ∧ length k q p = N

def branch (N k q p : Nat) :=
  if h : Shape N k q p then
    both (tag k q p) ((checked k q (by have := h.2.2.1; omega : 0 < p)).shift (headLen k q p))
  else reject

def family (N : Nat) :=
  Net.any N fun k => .any N fun q => .any N fun p => branch N k.val q.val p.val

def Yes (N : Nat) (w : Nat → Bool) :=
  ∃ k q p, ∃ h : Shape N k q p, Matches k q p w ∧
    RawYes k q (by have := h.2.2.1; omega : 0 < p) (fun i => w (headLen k q p + i))

theorem branch_iff (N k q p : Nat) (w : Nat → Bool) :
    (branch N k q p).eval w = true ↔
      ∃ h : Shape N k q p, Matches k q p w ∧
        RawYes k q (by have := h.2.2.1; omega : 0 < p) (fun i => w (headLen k q p + i)) := by
  by_cases h : Shape N k q p
  · rw [branch,dif_pos h,both_iff,tag_iff,eval_shift,raw_language]
    exact ⟨fun x => ⟨h,x⟩,fun ⟨_,x⟩ => x⟩
  · simp [branch,h,reject_false]

theorem family_iff (N : Nat) (w : Nat → Bool) :
    (family N).eval w = true ↔ Yes N w := by
  simp only [family,any_iff,branch_iff]
  constructor
  · rintro ⟨k,q,p,h,b,t⟩
    exact ⟨_,_,_,h,b,t⟩
  · rintro ⟨k,q,p,h,b,t⟩
    have e := h.2.2.2
    unfold length headLen at e
    exact ⟨⟨k,by omega⟩,⟨q,by omega⟩,⟨p,by omega⟩,h,b,t⟩

theorem branch_bound (N k q p : Nat) :
    (branch N k q p).Fits N 9 (14*(N+1)^4) := by
  unfold branch
  split
  · rename_i h
    have e := h.2.2.2
    unfold length at e
    have hp : 0 < p := by have := h.2.2.1; omega
    have a := (tag_fits k q p).weaken (by omega : headLen k q p ≤ N)
      (Nat.le_refl _) (Nat.le_refl _)
    have b := (checked_fits hp k q).shift (headLen k q p)
    rw [e] at b
    apply (fits_both a b).weaken (Nat.le_refl _) (Nat.le_refl _)
    have u := checked_bound hp (by omega : rawLength k q p ≤ N)
    have v : N+1 ≤ (N+1)^4 :=
      Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
        (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  · exact (reject_fits N).weaken (Nat.le_refl _) (by decide)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))

theorem family_bound (N : Nat) : (family N).Fits N 12 (17*(N+1)^7) := by
  have t := fits_any (g := fun k : Fin N => Net.any N fun q =>
    Net.any N fun p => branch N k.val q.val p.val)
    (fun k => fits_any fun q => fits_any fun p => branch_bound N k.val q.val p.val)
  apply t.weaken (Nat.le_refl _) (Nat.le_refl _)
  have f := Nat.le_refl N
  exact level (c := 16) (d := 6) f (level (c := 15) (d := 5) f
    (level (c := 14) (d := 4) f (Nat.le_refl _)))

/-- Nonuniform AC⁰. All inputs of length N, including malformed ones,
use the same net. The family above also supplies an executable generator.
No complexity assertion about that generator is assumed. -/
def AC0 (L : Nat → (Nat → Bool) → Prop) : Prop :=
  ∃ (d a e : Nat) (build : Nat → Net), ∀ N,
    (build N).Fits N d (a*(N+1)^e) ∧ ∀ w, (build N).eval w = true ↔ L N w

theorem in_AC0 : AC0 Yes := ⟨12,17,7,family,fun N => ⟨family_bound N,family_iff N⟩⟩

end ATL.CPreCircuit
