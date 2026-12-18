import ATL.Complexity.FixedComplete
import ATL.Complexity.TapeShift

/-! Advance past one unary header or reject at the first blank. -/
namespace ATL.Complexity.ValidHeader
open Encoding TickPath DecisionLink InputCursor
variable {a : Nat} {s : Tape a} {i : Int} {w : Word}

def skipOne (a : Nat) : Machine 3 a where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ y := match y with
    | .input true => ⟨0,y,.right⟩
    | .input false => ⟨1,y,.right⟩
    | _ => ⟨2,y,.stay⟩

theorem skip (k : Nat) (h : At s i (putHeader k w)) :
    Call (skipOne a) i s (k+1) true (i+↑(k+1 : Nat)) s := by
  induction k generalizing i with
  | zero =>
    have t : Path (skipOne a) ⟨0,i,s⟩ 1 ⟨1,i+Motion.right.offset,s⟩ :=
      unchanged rfl (head h) rfl
    exact ⟨1,t,rfl⟩
  | succ k ih =>
    have t : Path (skipOne a) ⟨0,i,s⟩ 1 ⟨0,i+Motion.right.offset,s⟩ :=
      unchanged rfl (head h) rfl
    obtain ⟨q,p,e⟩ := ih (tail h)
    rw [show i+↑(k+1+1 : Nat) = i+1+↑(k+1 : Nat) by omega,Nat.add_comm (k+1)]
    exact ⟨q,join t p,e⟩

theorem missing (h : At s i w) (bad : readHeader w = none) :
    Call (skipOne a) i s (w.length+1) false (i+w.length) s := by
  induction w generalizing i with
  | nil =>
    have t : Path (skipOne a) ⟨0,i,s⟩ 1 ⟨2,i+Motion.stay.offset,s⟩ :=
      unchanged rfl (empty h) rfl
    exact ⟨2,t,rfl⟩
  | cons b w ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at bad
      have t : Path (skipOne a) ⟨0,i,s⟩ 1 ⟨0,i+Motion.right.offset,s⟩ :=
        unchanged rfl (head h) rfl
      obtain ⟨q,p,e⟩ := ih (tail h) bad
      rw [List.length_cons,show i+↑(w.length+1 : Nat) = i+1+w.length by omega,
        Nat.add_comm (w.length+1)]
      exact ⟨q,join t p,e⟩

end ATL.Complexity.ValidHeader
