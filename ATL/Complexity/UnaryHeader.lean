import ATL.Complexity.InputCursor

/-! A positive unary header on one tape. Controls 0 and 1 distinguish
the first cell from a nonempty run of ones. Controls 2 and 3 are exits. -/
namespace ATL.Complexity.UnaryHeader
open Encoding Block TickPath DecisionLink InputCursor

variable {a : Nat} {s : Tape a} {i : Int} {w r : Word}

def scan (a : Nat) : Machine 4 a where
  start := 0
  answer q := if q.val < 2 then none else some (q == 2)
  transition q y :=
    match y with
    | .input true => ⟨1,y,.right⟩
    | .input false => if q == 1 then ⟨2,y,.right⟩ else ⟨3,y,.stay⟩
    | _ => ⟨3,y,.stay⟩

theorem ones (n : Nat) (h : At s i (putHeader n r)) :
    Path (scan a) ⟨1,i,s⟩ (n+1) ⟨2,i+((n+1 : Nat) : Int),s⟩ := by
  induction n generalizing i with
  | zero =>
    exact unchanged (m := .right) rfl (head h) rfl
  | succ n ih =>
    have step : Path (scan a) ⟨1,i,s⟩ 1 ⟨1,i+1,s⟩ :=
      unchanged (m := .right) rfl (head h) rfl
    have p := join step (ih (tail h))
    rw [show 1+(n+1) = n+1+1 by omega,
      show i+1+((n+1 : Nat) : Int) = i+((n+1+1 : Nat) : Int) by omega] at p
    exact p

theorem terminated (n : Positive) (h : At s i (putHeader n.val r)) :
    Call (scan a) i s (n.val+1) true (i+((n.val+1 : Nat) : Int)) s := by
  rcases n with ⟨_|n,pos⟩
  · contradiction
  · have step : Path (scan a) ⟨0,i,s⟩ 1 ⟨1,i+1,s⟩ :=
      unchanged (m := .right) rfl (head h) rfl
    have p := join step (ones n (tail h))
    rw [show 1+(n+1) = n+1+1 by omega,
      show i+1+((n+1 : Nat) : Int) = i+((n+1+1 : Nat) : Int) by omega] at p
    exact ⟨2,p,rfl⟩

theorem success (h : At s i w) {d : Positive} (ok : positive.read w = some (d,r)) :
    Call (scan a) i s (d.val+1) true (i+(d.val+1 : Nat)) s ∧
    At s (i+(d.val+1 : Nat)) r ∧ w.length = d.val+1+r.length := by
  rw [(positive.exactRead ..).mp ok] at h ⊢
  have next := skip (positive.bits d) h
  have len : (positive.bits d).length = d.val+1 := by simp [positive,putHeader_length]
  rw [len] at next
  rw [List.length_append,len]
  simp only [positive,← putHeader_append,List.nil_append] at h
  exact ⟨terminated d h,next,rfl⟩

theorem exhausted (h : At s i w) (bad : readHeader w = none)
    (q : Fin 4) (live : q.val < 2) :
    Path (scan a) ⟨q,i,s⟩ (w.length+1) ⟨3,i+w.length,s⟩ := by
  have act : (scan a).answer q = none := by simp [scan,live]
  induction w generalizing i q with
  | nil =>
    exact unchanged (m := .stay) act (empty h) rfl
  | cons b w ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at bad
      have step : Path (scan a) ⟨q,i,s⟩ 1 ⟨1,i+1,s⟩ :=
        unchanged (m := .right) act (head h) rfl
      have p := join step (ih (tail h) bad 1 (by decide) rfl)
      rw [List.length_cons,show w.length+1+1 = 1+(w.length+1) by omega,
        show i+((w.length+1 : Nat) : Int) = i+1+w.length by omega]
      exact p

theorem failure (h : At s i w) (bad : positive.read w = none) :
    ∃ t, 0 < t ∧ t ≤ w.length+1 ∧ Call (scan a) i s t false (i+(t-1 : Nat)) s := by
  cases e : readHeader w with
  | none =>
    refine ⟨w.length+1,Nat.succ_pos _,Nat.le_refl _,3,?_,rfl⟩
    rw [Nat.add_sub_cancel]
    exact exhausted h e 0 (by decide)
  | some pair =>
    obtain ⟨n,r⟩ := pair
    cases n with
    | zero =>
      rw [(readHeader_iff ..).mp e] at h
      exact ⟨1,Nat.zero_lt_one,by omega,3,unchanged (m := .stay) rfl (head h) rfl,rfl⟩
    | succ n => simp [positive,readPositive,e] at bad

end ATL.Complexity.UnaryHeader
