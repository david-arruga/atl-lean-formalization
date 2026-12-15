import ATL.Complexity.CompareLoop
import ATL.Complexity.WidthCheck

/-! Validate the binary start field before entering the game rows.
The marked pass counts the bits. The second pass compares the value
and restores the tape. A final width scan advances on success only. -/
namespace ATL.Complexity.StartIndex
open Encoding Block TapeView TapeSweep TickPath WidthControl WidthPass WidthReturn WidthEntry
open CompareControl ComparePass CompareLoop DecisionLink DecisionSeq GameHeaders

def beginCompare (l : Strip) (n : Nat) (u w : Word) :=
  view compareTM.start (zero :: bank l (plain n)) (u.map tag ++ suffixCells w)

theorem enter_compare (l : Strip) (n : Nat) (u w : Word) (pos : 0 < u.length) :
    Path compareTM (beginCompare l n u w) 2 (ready l (plain n) u w true) := by
  cases u with
  | nil => contradiction
  | cons b u =>
    have a : Path compareTM (beginCompare l n (b :: u) w) 1
        (view (ctl true 1) (bank l (plain n)) (zero :: ((b :: u).map tag ++ suffixCells w))) :=
      left _ _ rfl rfl
    exact join a (back (l := bank l (plain n)) _ (by simp [bank]) rfl rfl)

theorem restore_view (k p q : Positive) (w : Word) (ok : Bool) :
    finish (prior k p) (q.val-1) w ok =
      ⟨ctl ok 20,consumed k p q,Machine.initialTape (bits k p q w)⟩ := by
  simpa only [CompareLoop.finish,raw,List.reverse_nil,List.map_nil,List.length_nil,Int.natCast_zero,
    Int.add_zero,List.nil_append] using finish_view k p q [] w (ctl ok 20)

abbrev test := follow WidthControl.machine compareTM
abbrev scanner := follow test WidthCheck.scanner

def time (n : Nat) := WidthCheck.limit n + (2+n*cost n)
def total (n : Nat) := time n + WidthCheck.limit n

theorem tested (k p q : Positive) (u w : Word) (len : u.length = indexWidth q.val) :
    let s := Machine.initialTape (a := 3) (bits k p q (u ++ w))
    ∃ t ≤ time (bits k p q (u ++ w)).length,
      Call test (consumed k p q) s t (readIndex q.val (u ++ w)).isSome (consumed k p q) s := by
  let n := (bits k p q (u ++ w)).length
  have cap : q.val-1+u.length ≤ n := by
    unfold n
    rw [length,List.length_append]
    unfold consumed
    omega
  obtain ⟨a,le,first⟩ := WidthCheck.prepare k p q u w len
  have enter := enter_compare (prior k p) (q.val-1) u w (by rw [len]; exact indexWidth_pos _)
  obtain ⟨b,le',res,path,e⟩ := loop (prior k p) (plain (q.val-1)) u w true n
    (by rw [width,len]) (by simpa [plain] using cap)
  rw [show (plain (q.val-1)).length = q.val-1 by simp [plain],restore_view] at path
  have eq : res = (readIndex q.val (u ++ w)).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [e,IndexOrder.valid q.val u w len,IndexOrder.fits,plain_mass]
    have := q.property
    simp only [Bool.not_true,Bool.toNat_false,Nat.add_zero]
    omega
  have bound : a ≤ WidthCheck.limit n :=
    Nat.le_trans le (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨a+(2+b),Nat.add_le_add bound (Nat.add_le_add (Nat.le_refl _)
    (Nat.le_trans le' (Nat.mul_le_mul_right _ (by omega)))),?_⟩
  let mid := done (prior k p) (q.val-1) u w
  exact pass (M := WidthControl.machine) (N := compareTM) (j := mid.head) (v := mid.tape)
    ⟨14,first,rfl⟩ ⟨_,join enter path,(exit res).trans (congrArg some eq)⟩

theorem full_field (k p q : Positive) (u w : Word) (len : u.length = indexWidth q.val) :
    let s := Machine.initialTape (a := 3) (bits k p q (u ++ w))
    let ok := (readIndex q.val (u ++ w)).isSome
    ∃ t ≤ total (bits k p q (u ++ w)).length,
      Call scanner (consumed k p q) s t ok
        (if ok then (consumed k p q : Int)+u.length else consumed k p q) s := by
  obtain ⟨t,le,run⟩ := tested k p q u w len
  dsimp only
  cases e : (readIndex q.val (u ++ w)).isSome with
  | false =>
    rw [e] at run
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),fail _ run⟩
  | true =>
    rw [e] at run
    obtain ⟨v,h,p⟩ := WidthCheck.enough k p q u w len
    exact ⟨t+v,Nat.add_le_add le h,pass run p⟩

end ATL.Complexity.StartIndex
