import ATL.Complexity.CountReturn
import ATL.Encoding.RowScan

/-! Inspect one item before charging it to the count. The menu terminator
is marked only after a nonempty string of ones. -/
namespace ATL.Complexity.CountItem
open Encoding Block Skip TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl

def item : Bool → Reader
  | false => fun w => w.tail?
  | true => dropValue positive

theorem nonempty (m : Bool) (k d j : Nat) (g : Word) : leftSide m k d j g ≠ [] := by
  simp [leftSide,CountControl.guard]

theorem mark_bit (k d j : Nat) (g : Word) (b : Bool) (w : Word) :
    Path (machine false) (cursor false k d j g (b :: w)) 1 (tagged false k d j g b w) :=
  back (l := leftSide false k d j g) (suffixCells w) (nonempty _ _ _ _ _)
    (M := machine false) (p := 0) (q := 2) (x := .input b) (y := tag b) rfl rfl

theorem scan_ones (k d j n : Nat) (g w : Word) :
    Path (machine true) (cursor true k d j g (plain (n+1) ++ w)) (n+1)
      (view 1 (leftSide true k d j (g ++ plain (n+1))) (suffixCells w)) := by
  have a := right (leftSide true k d j g) (units n ++ suffixCells w)
    (M := machine true) (p := 0) (q := 1) (x := one) (y := one) rfl rfl
  have b := forward (plain n) (fun _ => one) (fun _ => one)
    (one :: leftSide true k d j g) (suffixCells w)
    (M := machine true) (p := 1) rfl (by intro; rfl)
  rw [extend]
  have p := join a (by simpa [plain,units,raw,one] using b :
    Path (machine true) (view 1 (one :: leftSide true k d j g) (units n ++ suffixCells w)) n
      (view 1 (units n ++ one :: leftSide true k d j g) (suffixCells w)))
  rw [Nat.add_comm] at p
  rw [show plain (n+1) = true :: plain n from List.replicate_succ]
  simpa [cursor,suffixCells,units,raw,plain,List.append_assoc,one] using p

theorem success {m : Bool} (k d j : Nat) (g : Word) {w r : Word} (ok : item m w = some r) :
    ∃ u b, w = u ++ b :: r ∧ Path (machine m) (cursor m k d j g w) (u.length+1)
      (tagged m k d j (g ++ u) b r) := by
  cases m with
  | false =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases ok
      exact ⟨[],b,rfl,by rw [List.append_nil]; exact mark_bit ..⟩
  | true =>
    obtain ⟨⟨_|n,h⟩,e⟩ := (drop_exact positive ..).mp ok
    · contradiction
    change w = putHeader (n+1) [] ++ r at e
    rw [WidthEntry.header,List.append_assoc,List.singleton_append] at e
    refine ⟨plain (n+1),false,e,?_⟩
    rw [e,show (plain (n+1)).length = n+1 by simp [plain]]
    exact join (scan_ones k d j n g (false :: r)) (back (l := leftSide true k d j (g ++ plain (n+1)))
      (suffixCells r) (nonempty _ _ _ _ _) (M := machine true) (p := 1) (q := 2)
      (x := zero) (y := tag false) rfl rfl)

theorem unterminated {w : Word} (h : readHeader w = none) : w = plain w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at h
      rw [List.length_cons,show plain (w.length+1) = true :: plain w.length from List.replicate_succ]
      exact congrArg (List.cons true) (ih h)

theorem failure {m : Bool} (k d j : Nat) (g : Word) {w : Word} (bad : item m w = none) :
    ∃ t ≤ w.length+1, ∃ y, Path (machine m) (cursor m k d j g w) t y ∧
      (machine m).answer y.control = some false := by
  cases w with
  | nil =>
    exact ⟨1,Nat.le_refl _,view 10 (leftSide m k d j g) [.blank],stay _ _ rfl rfl,rfl⟩
  | cons b w =>
    cases m with
    | false => contradiction
    | true =>
      cases b with
      | false =>
        exact ⟨1,by omega,view 10 (leftSide true k d j g) (suffixCells (false :: w)),
          stay _ _ rfl rfl,rfl⟩
      | true =>
        have h : readHeader (true :: w) = none := by
          simp only [item,dropValue,Option.map_eq_none_iff,positive,readPositive,readHeader] at bad
          cases e : readHeader w with
          | none => simp [readHeader,e]
          | some pair => simp [e] at bad
        have a := scan_ones k d j w.length g []
        rw [List.append_nil,← show true :: w = plain (w.length+1) from unterminated h] at a
        exact ⟨w.length+1+1,Nat.le_refl _,view 10 _ [.blank],
          join a (stay _ _ rfl rfl),rfl⟩

end ATL.Complexity.CountItem
