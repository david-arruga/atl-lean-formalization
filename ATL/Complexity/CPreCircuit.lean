import ATL.Encoding.Fields

/-! Unbounded fan-in Boolean formulas with input negations. Count every
occurrence, even when two children denote the same formula. Empty OR
and AND gates supply constants with no input reads. -/
namespace ATL.CPreCircuit

inductive Net where
  | lit (index : Nat) (value : Bool)
  | any (n : Nat) (g : Fin n → Net)
  | all (n : Nat) (g : Fin n → Net)

namespace Net

def eval : Net → (Nat → Bool) → Bool
  | .lit i b, w => w i == b
  | .any r g, w => (List.finRange r).any fun i => (g i).eval w
  | .all r g, w => (List.finRange r).all fun i => (g i).eval w

/-- Count a signed literal as one leaf. -/
def size : Net → Nat
  | .lit .. => 1
  | .any _ g | .all _ g => (List.ofFn fun i => (g i).size).sum + 1

/-- An unnegated input is at depth zero. Background gates add one. -/
def depth : Net → Nat
  | .lit _ b => if b then 0 else 1
  | .any _ g | .all _ g => (List.ofFn fun i => (g i).depth).foldr max 0 + 1

def bound : Net → Nat → Prop
  | .lit i _, N => i < N
  | .any _ g, N | .all _ g, N => ∀ i, (g i).bound N

def Fits (g : Net) (N d s : Nat) : Prop :=
  g.bound N ∧ g.depth ≤ d ∧ g.size ≤ s

variable {N N' d d' s s' e x y i r : Nat} {b : Bool} {w v : Nat → Bool}
  {a t : Net} {g : Fin r → Net}

theorem lit_iff : (lit i b).eval w = true ↔ w i = b := by simp [eval]

theorem any_iff : (any r g).eval w = true ↔ ∃ j, (g j).eval w = true := by
  simp [eval,List.any_eq_true]

theorem all_iff : (all r g).eval w = true ↔ ∀ j, (g j).eval w = true := by
  simp [eval,List.all_eq_true]

theorem bound_mono (h : a.bound N) (hN : N ≤ N') : a.bound N' := by
  induction a with
  | lit => exact Nat.lt_of_lt_of_le h hN
  | any r g ih | all r g ih =>
    rw [bound] at h ⊢
    exact fun j => ih j (h j)

/-- Any extension of the input beyond the stated width has the same value. -/
theorem eval_congr (h : a.bound N) (agree : ∀ j, j < N → w j = v j) :
    a.eval w = a.eval v := by
  induction a with
  | lit i b => rw [eval,eval,agree i h]
  | any r g ih | all r g ih =>
    rw [bound] at h
    have eq := funext fun j => ih j (h j)
    rw [eval,eval,eq]

theorem Fits.weaken (h : a.Fits N d s) (hN : N ≤ N') (hd : d ≤ d') (hs : s ≤ s') :
    a.Fits N' d' s' :=
  ⟨bound_mono h.1 hN,Nat.le_trans h.2.1 hd,Nat.le_trans h.2.2 hs⟩

theorem fits_lit (h : i < N) : (lit i b).Fits N 1 1 := by
  cases b <;> simp [Fits,bound,depth,size,h]

theorem fan_depth {f : Fin r → Nat} (h : ∀ j, f j ≤ d) :
    (List.ofFn f).foldr max 0 ≤ d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ,List.foldr_cons]
    exact Nat.max_le.mpr ⟨h 0,ih (f := fun j => f j.succ) (fun j => h j.succ)⟩

theorem fan_size {f : Fin r → Nat} (h : ∀ j, f j ≤ s) :
    (List.ofFn f).sum ≤ r*s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (f := fun j => f j.succ) (fun j => h j.succ)) (h 0)

theorem fits_any (h : ∀ j, (g j).Fits N d s) :
    (any r g).Fits N (d+1) (r*s+1) :=
  ⟨fun j => (h j).1,Nat.succ_le_succ (fan_depth (fun j => (h j).2.1)),
    Nat.succ_le_succ (fan_size (fun j => (h j).2.2))⟩

theorem fits_all (h : ∀ j, (g j).Fits N d s) :
    (all r g).Fits N (d+1) (r*s+1) :=
  ⟨fun j => (h j).1,Nat.succ_le_succ (fan_depth (fun j => (h j).2.1)),
    Nat.succ_le_succ (fan_size (fun j => (h j).2.2))⟩

def pair (a t : Net) (i : Fin 2) : Net := if i.val = 0 then a else t

def both (a t : Net) := all 2 (pair a t)
def either (a t : Net) := any 2 (pair a t)

theorem both_iff : (both a t).eval w = true ↔ a.eval w = true ∧ t.eval w = true := by
  rw [both,all_iff,Fin.forall_fin_two]
  rfl

theorem either_iff : (either a t).eval w = true ↔ a.eval w = true ∨ t.eval w = true := by
  rw [either,any_iff,Fin.exists_fin_two]
  rfl

theorem fits_both (h : a.Fits N d x) (u : t.Fits N e y) :
    (both a t).Fits N (max d e + 1) (x+y+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [both,bound,Fin.forall_fin_two]
    exact ⟨h.1,u.1⟩
  · change max a.depth (max t.depth 0) + 1 ≤ _
    have := h.2.1
    have := u.2.1
    omega
  · change a.size + (t.size + 0) + 1 ≤ _
    rw [Nat.add_zero]
    exact Nat.succ_le_succ (Nat.add_le_add h.2.2 u.2.2)

theorem fits_either (h : a.Fits N d x) (u : t.Fits N e y) :
    (either a t).Fits N (max d e + 1) (x+y+1) :=
  fits_both h u

end Net
end ATL.CPreCircuit
