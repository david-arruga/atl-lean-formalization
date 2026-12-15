import ATL.Complexity.RowReader

/-! Any fixed number of consecutive rows for one-bit state indices.
Induction tracks suffix position on the original word at every boundary. -/
namespace ATL.Complexity.BitRows
open Encoding Block Skip DecisionSeq TapeReader BitSlot BitTable RowReader

def time (n : Nat) := 2*n+3

theorem fields (two : Bool) (k : Positive) (a : Word) :
    Fields (reader two) (states two) time k a := by
  intro v d w ds h t suf
  have x := field two d (FrameEntry.context (a ++ v)) w ds h t suf
  have le : 2*w.length+3 ≤ time ((a ++ v) ++ (FrameEntry.bits d ++ w)).length := by
    simp only [time,List.length_append]; omega
  cases e : dropValue (index (states two)) t with
  | none =>
    rw [e] at x
    obtain ⟨u,l,p⟩ := x
    exact ⟨u,Nat.le_trans l le,p⟩
  | some r =>
    rw [e] at x
    obtain ⟨u,l,p⟩ := x
    exact ⟨u,Nat.le_trans l le,p⟩

theorem quadratic (n : Nat) : cost time n ≤ 16*(n+4)^2 := by
  simp only [cost,time,RowFields.delay,TableRead.budget,MenuFrame.cost,Nat.pow_two,
    Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_left_comm n 2]
  omega

def repeatRows (two : Bool) : Nat → Σ n, Machine n 3
  | 0 => ⟨_,stop 3 true⟩
  | i+1 => ⟨_,follow (RowReader.machine (reader two)) (repeatRows two i).2⟩

theorem reads (two : Bool) (k p : Positive) (g w : Word) (i : Nat) :
    let a := positive.bits k ++ (positive.bits p ++ g)
    Reads (repeatRows two i).2 (a ++ w) a.length
      (many (RowScan.row k.val p.val (states two)) i w) (i*(16*((a ++ w).length+4)^2)) := by
  induction i generalizing g w with
  | zero =>
    let a := positive.bits k ++ (positive.bits p ++ g)
    exact success (u := a) (r := w) rfl (Nat.le_refl _) (Nat.zero_le _) (stopped _ _ true)
  | succ i ih =>
    let a := positive.bits k ++ (positive.bits p ++ g)
    have h := RowReader.reads k p g w (fields two k _)
    dsimp only
    rw [repeatRows,many,Nat.succ_mul,Nat.add_comm (i*_)]
    apply chain (mono h (quadratic _))
    intro r e
    obtain ⟨y,rfl⟩ := (RowScan.exact_row ..).mp e
    have eq : a ++ ((rowBlock k.val p.val (states two)).bits y ++ r) =
        (positive.bits k ++ (positive.bits p ++ (g ++ y.bits))) ++ r := by
      simp [a,rowBlock]
    rw [eq,List.length_append,Nat.add_sub_cancel]
    simpa only [List.length_append] using ih (g ++ y.bits) r

end ATL.Complexity.BitRows
