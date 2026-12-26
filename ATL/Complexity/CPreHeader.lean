import ATL.Complexity.CPreCircuit

/-! A self-delimiting parameter block and the input shift that follows it.
The parameter block can be recognized on any stream, without inspecting
its suffix. -/
namespace ATL.CPreCircuit
open Encoding

def header (k q p : Nat) : Word :=
  putHeader k (putHeader q (putHeader p []))

def headLen (k q p : Nat) := k + 1 + (q + 1) + (p + 1)

theorem header_length (k q p : Nat) : (header k q p).length = headLen k q p := by
  simp only [header,headLen,putHeader_length,List.length_nil]
  omega

def starts (x : Word) (w : Nat → Bool) : Prop :=
  ∀ i : Fin x.length, w i.val = x.get i

def Matches (k q p : Nat) (w : Nat → Bool) := starts (header k q p) w

theorem starts_cons (b : Bool) (x : Word) (w : Nat → Bool) :
    starts (b :: x) w ↔ w 0 = b ∧ starts x (fun i => w (i+1)) := by
  change (∀ i : Fin (x.length+1), w i.val = (b :: x).get i) ↔ _
  constructor
  · intro h
    exact ⟨h 0,fun j => h j.succ⟩
  · rintro ⟨h,t⟩ i
    exact Fin.cases h (fun j => t j) i

/-- Two readings of a single field agree and leave the same stream
for all later fields. No equal-length assumption is needed. -/
theorem peel {a b : Nat} {x y : Word} {w : Nat → Bool}
    (h : starts (putHeader a x) w) (g : starts (putHeader b y) w) :
    a = b ∧ ∃ v, starts x v ∧ starts y v := by
  induction a generalizing b w with
  | zero =>
    cases b with
    | zero =>
      rw [putHeader,starts_cons] at h
      rw [putHeader,starts_cons] at g
      exact ⟨rfl,_,h.2,g.2⟩
    | succ b =>
      rw [putHeader,starts_cons] at h
      rw [putHeader,starts_cons] at g
      simp [h.1] at g
  | succ a ih =>
    cases b with
    | zero =>
      rw [putHeader,starts_cons] at h
      rw [putHeader,starts_cons] at g
      simp [h.1] at g
    | succ b =>
      rw [putHeader,starts_cons] at h
      rw [putHeader,starts_cons] at g
      have t := ih h.2 g.2
      exact ⟨congrArg Nat.succ t.1,t.2⟩

theorem unique {k q p k' q' p' : Nat} {w : Nat → Bool}
    (h : Matches k q p w) (g : Matches k' q' p' w) :
    k = k' ∧ q = q' ∧ p = p' := by
  unfold Matches header at h g
  obtain ⟨a,_,u,v⟩ := peel h g
  obtain ⟨b,_,r,s⟩ := peel u v
  exact ⟨a,b,(peel r s).1⟩

def prepend (k q p : Nat) (raw : Nat → Bool) (i : Nat) :=
  if h : i < (header k q p).length then (header k q p)[i] else raw (i - headLen k q p)

theorem prepend_matches (k q p : Nat) (raw : Nat → Bool) :
    Matches k q p (prepend k q p raw) := by
  intro i
  simp only [prepend,dif_pos i.isLt,List.get_eq_getElem]

theorem prepend_tail (k q p : Nat) (raw : Nat → Bool) :
    (fun i => prepend k q p raw (headLen k q p + i)) = raw := by
  funext i
  have h : ¬ headLen k q p + i < (header k q p).length := by rw [header_length]; omega
  simp [prepend,h]

/-- One conjunction over the literal at each header position.
Unlike a nested parse, this uses constant depth. -/
def tag (k q p : Nat) : Net :=
  .all (header k q p).length fun i => .lit i.val ((header k q p).get i)

theorem tag_iff (k q p : Nat) (w : Nat → Bool) :
    (tag k q p).eval w = true ↔ Matches k q p w := by
  simp only [tag,Net.all_iff,Net.lit_iff,Matches,starts]

theorem tag_fits (k q p : Nat) :
    (tag k q p).Fits (headLen k q p) 2 (headLen k q p + 1) := by
  unfold tag
  rw [← header_length]
  simpa only [Nat.mul_one] using
    (Net.fits_all (g := fun i : Fin (header k q p).length =>
      .lit i.val ((header k q p).get i)) (fun i => Net.fits_lit i.isLt))

namespace Net

/-- Translate all input ports by a common amount. -/
def shift (g : Net) (offset : Nat) : Net :=
  match g with
  | .lit i b => .lit (offset+i) b
  | .any r f => .any r fun i => (f i).shift offset
  | .all r f => .all r fun i => (f i).shift offset

theorem eval_shift (g : Net) (offset : Nat) (w : Nat → Bool) :
    (g.shift offset).eval w = g.eval (fun i => w (offset+i)) := by
  induction g with
  | lit => rfl
  | any r f ih | all r f ih => simp only [shift,eval,ih]

theorem depth_shift (g : Net) (offset : Nat) :
    (g.shift offset).depth = g.depth := by
  induction g with
  | lit => rfl
  | any r f ih | all r f ih => simp only [shift,depth,ih]

theorem size_shift (g : Net) (offset : Nat) :
    (g.shift offset).size = g.size := by
  induction g with
  | lit => rfl
  | any r f ih | all r f ih => simp only [shift,size,ih]

theorem bound_shift {g : Net} {N : Nat} (h : g.bound N) (offset : Nat) :
    (g.shift offset).bound (offset+N) := by
  induction g with
  | lit => exact Nat.add_lt_add_left h _
  | any r f ih | all r f ih =>
    rw [bound] at h
    rw [shift,bound]
    exact fun i => ih i (h i)

theorem Fits.shift {g : Net} {N d s : Nat} (h : g.Fits N d s) (offset : Nat) :
    (g.shift offset).Fits (offset+N) d s := by
  rw [Fits,depth_shift,size_shift]
  exact ⟨bound_shift h.1 offset,h.2⟩

end Net
end ATL.CPreCircuit
