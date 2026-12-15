import ATL.Encoding.GameScan

/-! Charges for attempted fields, including a failed last read. A header,
mask, checked state index or full syntax token counts as one attempt.
Bit operations, traversal of lists and arithmetic are separate costs. -/
namespace ATL.Encoding.ScanCost
open Block Skip

abbrev Run (α : Type) := Option (α × Word) × Nat

variable {α β : Type} {w : Word} {x : Run α}

def step (x : Run α) (f : α → Word → Run β) : Run β :=
  match x.1 with
  | none => (none,x.2)
  | some (a,r) =>
    let y := f a r
    (y.1,x.2+y.2)

def success (a : α) (w : Word) : Run α := (some (a,w),0)
def reject : Run α := (none,0)

def Bounded (w : Word) (x : Run α) : Prop :=
  match x.1 with
  | none => x.2 ≤ w.length+1
  | some (_,r) => x.2 + r.length ≤ w.length

theorem total (h : Bounded w x) : x.2 ≤ w.length+1 := by
  unfold Bounded at h
  split at h <;> omega

theorem compose {f : α → Word → Run β} (h : Bounded w x)
    (tail : ∀ a r, Bounded r (f a r)) : Bounded w (step x f) := by
  rcases x with ⟨_|⟨a,r⟩,n⟩
  · exact h
  · have j := tail a r
    simp only [Bounded,step] at h j ⊢
    split at j <;> omega

theorem erase (x : Run α) (f : α → Word → Run β) :
    (step x f).1 = x.1.bind (fun a => (f a.1 a.2).1) := by
  rcases x with ⟨_|⟨a,r⟩,n⟩ <;> rfl

theorem success_bound (a : α) (w : Word) : Bounded w (success a w) := by
  simp [Bounded,success]

theorem reject_bound (w : Word) : Bounded w (reject (α := α)) := Nat.zero_le _

def attempt (res : Option (α × Word)) : Run α := (res,1)

theorem charge (res : Option (α × Word)) (h : ∀ a r, res = some (a,r) → r.length < w.length) :
    Bounded w (attempt res) := by
  cases res with
  | none => exact Nat.succ_pos _
  | some v =>
    have := h v.1 v.2 rfl
    simp only [Bounded,attempt]
    omega

def header (w : Word) := attempt (positive.read w)

theorem header_bound (w : Word) : Bounded w (header w) := by
  apply charge
  intro a r h
  rw [(positive.exactRead ..).mp h]
  simp [positive,putHeader_length]

def tag (u : Option Word) := u.map fun r => ((),r)

def dest (q : Nat) (w : Word) := attempt (tag (dropValue (index q) w))

theorem dest_bound (q : Nat) (w : Word) : Bounded w (dest q w) := by
  apply charge
  intro a r h
  obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  obtain ⟨v,rfl⟩ := (drop_exact _ ..).mp hu
  simp [index,putIndex_length,indexWidth_pos]

def indices (q : Nat) : Nat → Word → Run Unit
  | 0, w => success () w
  | n+1, w => step (dest q w) fun _ => indices q n

theorem indices_bound (q n : Nat) (w : Word) : Bounded w (indices q n w) := by
  induction n generalizing w with
  | zero => exact success_bound ..
  | succ n ih => exact compose (dest_bound q w) (fun _ r => ih r)

theorem indices_eq (q n : Nat) (w : Word) :
    (indices q n w).1 = tag (many (dropValue (index q)) n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [indices,erase,many]
    simp only [dest,attempt,ih]
    cases dropValue (index q) w <;> rfl

end ATL.Encoding.ScanCost
