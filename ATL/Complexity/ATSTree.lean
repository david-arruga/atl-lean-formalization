import ATL.Encoding.GuardedRow

/-! MC-011. An indexed parser returns the typed formula tree, with
stored coalition vectors. All loops use word counters. Bit length,
shifts, index arithmetic and access to a list cell or vector entry
are unit operations. Partial payloads are charged even on failure. -/
namespace ATL.Complexity.ATSTree
open Encoding Guarded

abbrev Result (α : Type) := Bill (Option (α × Word))

variable {α β : Type}

def kept : Option (α × Word) → Nat
  | none => 0
  | some (_,r) => r.length

/-- An unsuccessful step may spend its entire input credit.
A successful step must leave the suffix credit for its caller. -/
def Paid (w : Word) (b : Nat) (r : Result α) :=
  r.cost + 24 * kept r.out ≤ 24 * w.length + b

def fail : Result α := ⟨none,12⟩
def finish (x : α) (w : Word) : Result α := ⟨some (x,w),4⟩

def after (r : Result α) (f : α → Word → Result β) : Result β :=
  match r.out with
  | none => ⟨none,r.cost+4⟩
  | some (a,u) =>
    let s := f a u
    ⟨s.out,r.cost+s.cost+4⟩

theorem after_out (r : Result α) (f : α → Word → Result β) :
    (after r f).out = r.out.bind (fun v => (f v.1 v.2).out) := by
  unfold after
  cases r.out <;> rfl

theorem paid_fail (w : Word) : Paid w 12 (fail (α := α)) := by
  simp [Paid,fail,kept]

theorem paid_finish (x : α) (w : Word) : Paid w 4 (finish x w) := by
  simp [Paid,finish,kept,Nat.add_comm]

theorem paid_after {w : Word} {b c : Nat} {r : Result α} {f : α → Word → Result β}
    (h : Paid w b r) (g : ∀ a u, Paid u c (f a u)) :
    Paid w (b+c+4) (after r f) := by
  unfold Paid at *
  unfold after
  cases e : r.out with
  | none =>
    simp only [e,kept] at h ⊢
    omega
  | some v =>
    obtain ⟨a,u⟩ := v
    have := g a u
    simp only [e,kept] at h this ⊢
    omega

/-- The extra prefix counter for the charge also stops at the
field boundary. It never measures the whole remaining suffix. -/
def available : Nat → Word → Nat
  | 0,_ | _+1,[] => 0
  | n+1,_ :: w => available n w + 1

theorem available_eq (n : Nat) (w : Word) : available n w = min n w.length := by
  induction n generalizing w with
  | zero => simp [available]
  | succ n ih =>
    cases w <;> simp only [available,List.length_nil,List.length_cons,ih] <;> omega

/-- Read the index width once. Charge every visited bit, including
the shift, addition, prefix count and control flow, plus the final
range test. The result can be missing at a non-power-of-two width. -/
def atom (p : Nat) (w : Word) : Result (Fin p) :=
  ⟨readIndex p w,24 * available (indexWidth p) w + 16⟩

/-- The mask charge includes both prefix traversals, length,
allocation, copying to the vector, suffix advance and prefix count. -/
def mask (k : Nat) (w : Word) : Result (Vector Bool k) :=
  ⟨readMask k w,24 * available k w + 16⟩

theorem paid_atom (p : Nat) (w : Word) : Paid w 16 (atom p w) := by
  simp only [Paid,atom,available_eq]
  cases e : readIndex p w with
  | none => simp only [kept]; omega
  | some v =>
    obtain ⟨i,u⟩ := v
    have d := congrArg List.length ((readIndex_iff ..).mp e)
    rw [putIndex_length] at d
    simp only [kept]
    omega

theorem paid_mask (k : Nat) (w : Word) : Paid w 16 (mask k w) := by
  simp only [Paid,mask,available_eq]
  cases e : readMask k w with
  | none => simp only [kept]; omega
  | some v =>
    obtain ⟨v,u⟩ := v
    have d := congrArg List.length ((readMask_iff ..).mp e)
    rw [List.length_append,Vector.length_toList] at d
    simp only [kept]
    omega

end ATL.Complexity.ATSTree
