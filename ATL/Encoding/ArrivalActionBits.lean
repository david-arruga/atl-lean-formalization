import ATL.Encoding.ArrivalEndpoint

/-! A profile is a sequence of unary action indices. Skip whole fields,
then decrement the requested index. Charge every visited bit. -/
namespace ATL.Encoding.Listed.Forward.ActionBits
open Wire.Pull.Path
variable {k : Nat} {d : Menus k}

def pack : Spine → Word
  | [] => []
  | a::as => putHeader a (pack as)

def compare : Nat → Word → Bool × Nat
  | _, [] => (false,0)
  | i, false::_ => (i == 0,1)
  | 0, true::_ => (false,1)
  | i+1, true::w =>
    let t := compare i w
    (t.1,t.2+1)

theorem comparison (i a : Nat) (w : Word) :
    compare i (putHeader a w) = (decide (a=i),min i a+1) := by
  induction a generalizing i with
  | zero => simp [putHeader,compare,eq_comm]; exact Bool.eq_iff_iff.mpr (by simp)
  | succ a ih =>
    cases i with
    | zero => simp [putHeader,compare]
    | succ i =>
      rw [putHeader,compare,ih]
      simp only [Nat.succ.injEq,Prod.mk.injEq,true_and]
      omega

def inspect (i : Nat) : Nat → Word → Bool × Nat
  | 0,w => compare i w
  | _+1,[] => (false,0)
  | n+1,b::w =>
    let t := inspect i (if b then n+1 else n) w
    (t.1,t.2+1)
termination_by _ w => w.length

theorem skip (i j a : Nat) (w : Word) :
    inspect i (j+1) (putHeader a w) =
      ((inspect i j w).1,(inspect i j w).2+a+1) := by
  induction a with
  | zero => rw [putHeader,inspect]; rfl
  | succ a ih =>
    rw [putHeader,inspect]
    simp only [if_true,ih]
    rfl

theorem inspect_eq (i j : Nat) (s : Spine) :
    (inspect i j (pack s)).1 = ((seek s j).1 == some i) ∧
    (inspect i j (pack s)).2 ≤ (pack s).length := by
  induction s generalizing j with
  | nil => cases j <;> simp [pack,inspect,compare,seek]
  | cons a s ih =>
    cases j with
    | zero =>
      rw [pack,inspect,comparison,seek,putHeader_length]
      simp
      exact ⟨Bool.eq_iff_iff.mpr (by simp),by omega⟩
    | succ j =>
      rw [pack,skip,seek,putHeader_length]
      exact ⟨(ih j).1,by have := (ih j).2; dsimp; omega⟩

theorem length (s : Spine) :
    (pack s).length = (s.map (fun a => a+1)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [pack,putHeader_length,ih,List.map_cons,List.sum_cons]

theorem profile (j : Joint d) : (pack (encodeJoint j)).length ≤ choices d := by
  rw [length,encodeJoint,List.map_map,choices]
  exact GameBounds.sum_mono _ _ _ (fun a => (j a).isLt)

end ATL.Encoding.Listed.Forward.ActionBits
